/- Pythagorean theorem in Lean 4, core Lean only (no Mathlib needed).
The theorem is stated for vectors with integer coordinates, which is the
equivalent coordinate form of the classical statement: for a right triangle
with legs `u` and `v`, the squared hypotenuse equals the sum of the squared
legs. The algebra is the same over the reals; integers keep the proof
checkable with nothing but Lean itself installed.
Check it with `lake build` (or `lean Pythagoras.lean` directly). -/

/-- Dot product of two vectors in Z^2. -/
def dot (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2

/-- Squared length of a vector in Z^2. -/
def normSq (u : Int × Int) : Int := u.1 ^ 2 + u.2 ^ 2

/-- Coordinate identity: expanding the squares, the cross terms are exactly
twice the dot product, so they vanish when the vectors are perpendicular.
`grind` does the expansion: it rewrites `(u.1 + v.1) ^ 2` as
`u.1 ^ 2 + 2 * u.1 * v.1 + v.1 ^ 2` (and likewise for the second coordinate),
then uses `h` to replace `u.1 * v.1 + u.2 * v.2` by `0`. -/
theorem pythagoras_coords {u v : Int × Int}
    (h : u.1 * v.1 + u.2 * v.2 = 0) :
    (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2
      = (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) := by
  grind

/-- The Pythagorean theorem for integer vectors: if `u` and `v` are
perpendicular (dot product zero), the squared length of `u + v` is the sum
of the squared lengths. Vector addition is coordinatewise, so `u + v` is the
vector `(u.1 + v.1, u.2 + v.2)`. This follows from `pythagoras_coords` by
unfolding the definitions of `dot` and `normSq`. -/
theorem pythagoras {u v : Int × Int} (h : dot u v = 0) :
    normSq (u.1 + v.1, u.2 + v.2) = normSq u + normSq v :=
  pythagoras_coords h

/-- Coordinate identity for the difference. -/
theorem pythagoras_sub_coords {u v : Int × Int}
    (h : u.1 * v.1 + u.2 * v.2 = 0) :
    (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2
      = (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) := by
  grind

/-- The same statement with the difference: the hypotenuse can also be
written as `u - v`, the vector joining the ends of the two legs. -/
theorem pythagoras_sub {u v : Int × Int} (h : dot u v = 0) :
    normSq (u.1 - v.1, u.2 - v.2) = normSq u + normSq v :=
  pythagoras_sub_coords h

/-- Sanity check: the 3-4-5 triangle. The vector `(3, 4)` has squared
length `25`, which is `5 ^ 2`, exactly as the classical theorem predicts:
`3 ^ 2 + 4 ^ 2 = 9 + 16 = 25 = 5 ^ 2`. -/
example : normSq (3, 4) = 5 ^ 2 := by decide

#print axioms pythagoras
#print axioms pythagoras_sub
