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

/-- A square is a product with itself. Proved by unfolding the power:
`a ^ 2 = a ^ 1 * a = (a ^ 0 * a) * a = (1 * a) * a = a * a`. -/
theorem sq_two (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Coordinate identity: expanding the squares, the cross terms are exactly
twice the dot product, so they vanish when the vectors are perpendicular.
Each step is visible: `sq_two` turns every square into a product,
`Int.add_mul` and `Int.mul_add` distribute the products over the sums,
`Int.mul_comm` lines the cross terms up, and `omega` finishes by linear
arithmetic from `h`, since the difference of the two sides is exactly
`2 * (u.1 * v.1 + u.2 * v.2) = 2 * 0`. -/
theorem pythagoras_coords {u v : Int × Int}
    (h : u.1 * v.1 + u.2 * v.2 = 0) :
    (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2
      = (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [sq_two, Int.add_mul, Int.mul_add, Int.mul_comm v.1 u.1, Int.mul_comm v.2 u.2]
  omega

/-- The Pythagorean theorem for integer vectors: if `u` and `v` are
perpendicular (dot product zero), the squared length of `u + v` is the sum
of the squared lengths. Vector addition is coordinatewise, so `u + v` is the
vector `(u.1 + v.1, u.2 + v.2)`. This follows from `pythagoras_coords` by
unfolding the definitions of `dot` and `normSq`. -/
theorem pythagoras {u v : Int × Int} (h : dot u v = 0) :
    normSq (u.1 + v.1, u.2 + v.2) = normSq u + normSq v :=
  pythagoras_coords h

/-- Coordinate identity for the difference, proved with the same visible
steps (`Int.sub_mul` and `Int.mul_sub` distribute over subtraction). -/
theorem pythagoras_sub_coords {u v : Int × Int}
    (h : u.1 * v.1 + u.2 * v.2 = 0) :
    (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2
      = (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [sq_two, Int.sub_mul, Int.mul_sub, Int.mul_comm v.1 u.1, Int.mul_comm v.2 u.2]
  omega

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
