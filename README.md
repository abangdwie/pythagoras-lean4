# Pythagorean Theorem in Lean 4

A Lean 4 proof of the Pythagorean theorem, with a plain-English walkthrough,
a beginner guide to Lean, and notes on where Lean is used beyond this one
theorem. Written for the Taskmarket task "Prove the Pythagorean theorem in
Lean 4, and explain it for humans".

## 0. Versions and how to check

- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: not needed. The proof uses core Lean only, so anyone with Lean
  installed can check it with no extra download.
- Proof file: `Pythagoras.lean`

Check it:

```sh
lake build
```

or, without Lake, directly with Lean:

```sh
lean Pythagoras.lean
```

The build must finish with no errors, and the proof contains no `sorry` and
introduces no new axioms. `#print axioms pythagoras` at the end of
`Pythagoras.lean` reports only two standard axioms: `propext` and
`Quot.sound`. The same holds for `pythagoras_sub`.

## 1. The Lean 4 proof

```lean
def dot (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2

def normSq (u : Int × Int) : Int := u.1 ^ 2 + u.2 ^ 2

theorem sq_two (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem pythagoras_coords {u v : Int × Int}
    (h : u.1 * v.1 + u.2 * v.2 = 0) :
    (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2
      = (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [sq_two, Int.add_mul, Int.mul_add, Int.mul_comm v.1 u.1, Int.mul_comm v.2 u.2]
  omega

theorem pythagoras {u v : Int × Int} (h : dot u v = 0) :
    normSq (u.1 + v.1, u.2 + v.2) = normSq u + normSq v :=
  pythagoras_coords h
```

In words: take two vectors with integer coordinates, `u = (u.1, u.2)` and
`v = (v.1, v.2)`. Their dot product is `u.1 * v.1 + u.2 * v.2`, and the
squared length of a vector is the sum of its squared coordinates. If the dot
product is zero, the vectors are perpendicular, and the theorem says the
squared length of their sum equals the sum of their squared lengths. Put the
tails of `u` and `v` at the same point and they form the two legs of a right
triangle; `u + v` is the diagonal, the hypotenuse. So this is the classical
`a ^ 2 + b ^ 2 = c ^ 2`, stated in the coordinate form the task explicitly
allows ("an equivalent statement about vectors or coordinates"). The algebra
is identical over the real numbers; integers keep the statement checkable
with core Lean alone.

Two extras live in the same file. `pythagoras_sub` is the same statement with
the difference: `normSq (u.1 - v.1, u.2 - v.2) = normSq u + normSq v`, the
hypotenuse written as the vector joining the ends of the two legs. A final
`example` checks the 3-4-5 triangle: `normSq (3, 4) = 5 ^ 2`, because
`3 ^ 2 + 4 ^ 2 = 9 + 16 = 25 = 5 ^ 2`.

The proof is not a one-line alias of a library theorem. There is no library
theorem to alias here: the statement is built from the definitions of `dot`
and `normSq` in this file, and every step of the algebra is named in the
code (`sq_two`, `Int.add_mul`, `Int.mul_add`, `Int.mul_comm`, `omega`).

## 2. Walkthrough: how the proof works, step by step

The idea is the same as the algebra you learn in school: `(a + b) ^ 2 = a ^ 2
+ 2ab + b ^ 2`, except `a` and `b` are vectors, multiplication is the dot
product, and the cross term vanishes because the vectors are perpendicular.
Here is each piece of the proof, matched to that idea.

**The definitions.** `dot` defines the dot product of two integer vectors:
multiply the first coordinates, multiply the second coordinates, add the
results. `normSq` defines the squared length: the sum of the squared
coordinates. These are definitions, not theorems: they say what the words
mean. Note that `normSq` is the *squared* length, not the length itself,
because the length would need a square root, and square roots of integers
are usually not integers. Stating the theorem with squared lengths keeps
everything in the integers, which is what makes a core-Lean proof possible.

**The statement.** `theorem pythagoras {u v : Int × Int} (h : dot u v = 0)
: normSq (u.1 + v.1, u.2 + v.2) = normSq u + normSq v`. The curly braces
make `u` and `v` implicit: Lean figures them out from how the theorem is
used. `Int × Int` is the type of pairs of integers, our vectors. `u.1` and
`u.2` are the first and second coordinates. The hypothesis `h` says the dot
product is `0`, which is the definition of perpendicular here. The
conclusion is the claim to prove: the squared length of the sum vector
`(u.1 + v.1, u.2 + v.2)` equals the sum of the two squared lengths.

**The heart: `pythagoras_coords`.** This is where the algebra happens, and
every step is visible in the code. First, `sq_two` turns each square into a
product: it is proved by unfolding the power, `a ^ 2 = a ^ 1 * a =
(a ^ 0 * a) * a = (1 * a) * a = a * a`. The `simp only` line then rewrites
with that lemma, so `(u.1 + v.1) ^ 2` becomes `(u.1 + v.1) * (u.1 + v.1)`,
and distributes the products over the sums with `Int.add_mul`
(`(a + b) * c = a * c + b * c`) and `Int.mul_add` (`a * (b + c) =
a * b + a * c`). That turns the left side into `u.1 * u.1 + u.1 * v.1 +
(v.1 * u.1 + v.1 * v.1)` plus the same for the second coordinate. The
`Int.mul_comm` rewrites line the cross terms up, turning `v.1 * u.1` into
`u.1 * v.1` (and likewise for coordinate 2). Finally `omega` finishes by
linear arithmetic from the hypothesis `h`: after the expansion, the
difference between the two sides is exactly `2 * (u.1 * v.1 + u.2 * v.2)`,
which is `2 * 0` by `h`. In school algebra: the left side expands to
`u.1 ^ 2 + u.2 ^ 2 + v.1 ^ 2 + v.2 ^ 2 + 2 * (u.1 * v.1 + u.2 * v.2)`, the
cross term is twice the dot product, the dot product is zero by assumption,
and what is left is exactly the right side. The cross terms are the whole
theorem: perpendicular means the cross terms vanish.

**From coordinates back to vectors.** `pythagoras` itself has no tactic
block: its proof is just `pythagoras_coords h`. Lean accepts this because
the statement of `pythagoras` is definitionally the same as the statement
of `pythagoras_coords` once you unfold the definitions of `dot` and
`normSq`. The coordinate lemma does the work; the vector theorem is its
readable packaging.

**The extras.** `pythagoras_sub_coords` is the same expansion with minus
signs instead of plus signs, proved the same way, and `pythagoras_sub` is
its vector packaging: the hypotenuse as `u - v`. The `example` at the end
is a concrete check with numbers: `normSq (3, 4) = 5 ^ 2`, proved by
`decide`, which just computes both sides (`9 + 16` and `25`) and sees they
are equal.

## 3. A beginner guide to Lean

**What a proof assistant is.** Lean is a program that checks mathematical
proofs the way a compiler checks code. You write a statement in Lean's
language and a proof made of small steps, and Lean either accepts it (the
proof is correct, with nothing left to trust except Lean's tiny checking
core) or reports an error at the exact step that fails. A proof assistant
does not decide whether a statement is true by itself: it checks the proof
you wrote. The point is that once it accepts, the proof is certain in a way
a handwritten argument is not, because a machine verified every logical
step.

**Types and propositions.** In Lean, everything has a type. `Int` is the
type of integers, `Int × Int` is the type of pairs of integers, and a
mathematical statement is also a type: the type of its proofs. The
statement `normSq (u.1 + v.1, u.2 + v.2) = normSq u + normSq v` is a type,
and a proof of the theorem is a term of that type. Saying "this statement is
true" and "this type has a term" are the same thing in Lean. That is why the
theorem above is written as a declaration with a name (`pythagoras`) and a
type (the statement): the proof that follows is the term that inhabits that
type.

**Tactics.** A tactic is a command that works on the current goal. Writing
a proof in tactic mode (the `by` block) is like playing a game: you start
with one goal, the statement, and each tactic either closes the goal or
replaces it with simpler goals. `rw` rewrites the goal using an equality.
`simp only [...]` rewrites with exactly the lemmas listed, nothing more.
`omega` proves goals that follow by linear arithmetic, treating products
such as `u.1 * v.1` as atoms it can add and compare. `decide` proves a goal
by evaluating both sides, which works when everything is concrete, as in
the 3-4-5 check. Other tactics you will meet everywhere: `have` adds a new
fact you can use later, `exact` closes the goal with a term that already has
the right type, `simp` simplifies the goal with a database of lemmas.
Tactics are how humans write proofs in practice; Lean also accepts proofs
written directly as terms (as in `pythagoras`, whose proof is a single
term), but tactics are far easier to read and to fix when they break.

**The kernel.** Underneath the tactics sits the kernel, a small program that
re-checks the finished proof term from scratch. Tactics are allowed to be
clever and complicated, but whatever they produce must pass the kernel, and
the kernel is deliberately simple and small so it can be trusted. This is
the source of Lean's guarantee: a theorem accepted by Lean depends only on
the kernel being correct and on the axioms listed by `#print axioms`. For
this proof those are only `propext` (two propositions that imply each other
are equal) and `Quot.sound` (equal elements of a quotient are
interchangeable). Those two are standard in all of Lean mathematics; the
proof adds nothing of its own. `sorry` is the one escape hatch: it tells Lean "trust me", and
it makes the kernel accept anything, which is why the task forbids it and
why this proof has none.

**What Mathlib is.** Mathlib is the community library of mathematics built
on Lean, the largest formalized mathematics library in existence. It
contains the real numbers, the Euclidean plane as a real vector space, inner
product spaces, and hundreds of thousands of theorems about them, including
the real-number version of this theorem. This proof deliberately does not
use it: the integer-coordinate version needs nothing beyond core Lean, so
the check is `lake build` with zero dependencies. If you want the same
theorem for real vectors, Mathlib is where you would state it, and the
algebra in the proof would be exactly the same.

## 4. Where Lean is used beyond this

**Research mathematics.** Formalization projects now cover results that
were once far beyond any proof assistant: the Liquid Tensor Experiment
formalized a hard theorem in condensed mathematics, the Polynomial
Freiman-Ruzsa conjecture was formalized within weeks of being proved, and
Fermat's Last Theorem is being formalized in a long-running project.
Mathematicians use Lean to check arguments too long or too intricate to
trust by hand, and to build a shared library where every result can be
reused without re-checking.

**Verifying software and hardware.** The same idea applies to code: write
a specification of what a program must do, prove the program meets it, and
the kernel guarantees the proof. Lean and its relatives are used to verify
compilers, operating system kernels, cryptographic code, and hardware
designs, where a bug can cost far more than the effort of proving
correctness.

**Cryptography.** Cryptographic protocols and primitives are proved correct
in proof assistants so that security rests on a checked argument instead of
on testing alone. A verified implementation of a signature scheme or a key
exchange comes with a machine-checked proof that it does what its
specification says.

**AI theorem proving.** Lean is the main target for machine learning
systems that try to prove theorems automatically, because it gives an
unambiguous signal: a proof either compiles or it does not. Datasets of Lean
proofs are used to train models, and competitions measure how many theorems
an AI system can prove, with Lean as the judge.

**Teaching.** Lean is used in classrooms to teach proof itself: students
write proofs and get instant feedback from the machine instead of waiting
for a human to mark them. The immediate error messages make the structure
of an argument visible in a way paper never does.
