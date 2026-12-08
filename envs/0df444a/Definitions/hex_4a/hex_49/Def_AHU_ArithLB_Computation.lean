-- Prove2me | Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
-- name    : AHU_ArithLB_Computation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:34.39425+00:00
-- url     : https://prove2.me/theorems/4a49a3da-0e5f-52c5-a592-ba99aae1c431
-- title:
--   Computations (straight-line code) over a field $F$, values $v(a)$, "computes", and the number of multiplication steps (§12.2)
-- statement:
--   Let $F$ be a field (the Lean definitions only need a commutative ring) and let the inputs be indeterminates indexed by a type $\sigma$. A **computation** with respect to $F$ is a finite sequence of steps $a_k \leftarrow b\,\theta\,c$, $\theta\in\{+,-,*\}$, where $a_k$ is a fresh variable and each operand $b$, $c$ is an input, an element of $F$ (a *constant*) or a variable $a_j$ assigned at an earlier step $j<k$. Variables are identified with the (0-based) number of the step that assigns them.
--
--   The **value** of an operand or variable is an element of $F[\sigma]$: $v(\text{input } i) = X_i$, $v(c) = c$ for $c\in F$, and $v(a_k) = v(b)\,\theta\,v(c)$ for the step $a_k\leftarrow b\,\theta\,c$. A computation **computes** a family of expressions $E$ if every expression of $E$ is the value of some variable. `mulCount` is the number of multiplication steps $a\leftarrow b*c$, every $*$ step counted (including multiplications by constants).
--
--   **Formalization Note.** "A variable not appearing in any previous step" and "variable names appearing on the left of the arrow at some previous step" are built into the type: step $k$ may name only variables $j<k$, so every computation is well formed. The book's shorthands $a\leftarrow b$ and $a\leftarrow -b$ are the steps $a\leftarrow b+0$, $a\leftarrow 0-b$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §12.2, Definition (computation) and the value v(a), pp. 429–430

import Mathlib

/-!
# Computations (straight-line code over a field) — AHU §12.2, pp. 429–430

Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974), §12.2,
Definition of a *computation* with respect to a field `F`, the value `v(a)` of a variable, and
"a computation computes `E`" (pp. 429–430, PDF 438–439).

A computation consists of a set of indeterminates called *inputs* (here indexed by a type `σ`),
and a sequence of steps `a ← b θ c` with `θ ∈ {+, −, *}`, where `a` is a fresh variable and each
of `b`, `c` is an input, an element of `F` (a *constant*), or a variable assigned at an earlier
step. Variables are identified with the (0-based) number of the step that assigns them, so the
"earlier step" condition is built into the type: an operand of step `k` may only name a variable
`j : Fin k`. Values live in the polynomial ring `F[σ] = MvPolynomial σ F`:
`v(input i) = X i`, `v(c) = C c` for `c ∈ F`, and `v(a) = v(b) θ v(c)` for the step `a ← b θ c`.
A computation *computes* a family of expressions if each of them is the value of some variable.
`mulCount` is the number of multiplication steps `a ← b * c` (every `*` step, including
multiplication by a constant).
-/

namespace AHU.ArithLB

open MvPolynomial

/-- The operation `θ ∈ {+, −, *}` of a step `a ← b θ c` (p. 430). -/
inductive Op
  | add
  | sub
  | mul
  deriving DecidableEq

/-- An operand of step number `k` (0-based): an input indeterminate, an element of `F`
(a constant), or the variable assigned at an earlier step `j < k` (p. 430, item 3). -/
inductive Operand (σ F : Type*) (k : ℕ)
  | input (i : σ)
  | const (c : F)
  | var (j : Fin k)

/-- Step number `k` of a computation: `a_k ← b θ c` (p. 430, item 3). -/
structure Step (σ F : Type*) (k : ℕ) where
  op : Op
  left : Operand σ F k
  right : Operand σ F k

/-- A computation with respect to `F` with inputs indexed by `σ`: a finite sequence of steps,
step `k` assigning the fresh variable number `k` (pp. 429–430). -/
structure Computation (σ F : Type*) where
  length : ℕ
  step : (k : Fin length) → Step σ F k.val

variable {σ F : Type*} [CommRing F]

/-- `b θ c` in a commutative ring. -/
def Op.apply {R : Type*} [CommRing R] : Op → R → R → R
  | .add, b, c => b + c
  | .sub, b, c => b - c
  | .mul, b, c => b * c

/-- Value of an operand, given the values `v j` of the earlier variables `j < k`:
`v(input i) = X i`, `v(c) = C c` for a constant `c ∈ F` (p. 430). -/
noncomputable def Operand.value {k : ℕ} (v : Fin k → MvPolynomial σ F) :
    Operand σ F k → MvPolynomial σ F
  | .input i => X i
  | .const c => C c
  | .var j => v j

/-- Value of the right side `b θ c` of a step, given the values of the earlier variables. -/
noncomputable def Step.value {k : ℕ} (s : Step σ F k) (v : Fin k → MvPolynomial σ F) :
    MvPolynomial σ F :=
  s.op.apply (s.left.value v) (s.right.value v)

/-- Values `v(a_0), …, v(a_{k-1})` of the first `k` variables of a computation. -/
noncomputable def Computation.prefixValues (P : Computation σ F) :
    (k : ℕ) → k ≤ P.length → Fin k → MvPolynomial σ F
  | 0, _ => Fin.elim0
  | k + 1, h =>
    Fin.snoc (α := fun _ => MvPolynomial σ F) (P.prefixValues k (Nat.le_of_succ_le h))
      ((P.step ⟨k, h⟩).value (P.prefixValues k (Nat.le_of_succ_le h)))

/-- The value `v(a_k)` of the variable assigned at step `k` (p. 430). -/
noncomputable def Computation.value (P : Computation σ F) : Fin P.length → MvPolynomial σ F :=
  P.prefixValues P.length le_rfl

/-- The values of the left and right operands of step `k`. -/
noncomputable def Computation.leftValue (P : Computation σ F) (k : Fin P.length) :
    MvPolynomial σ F :=
  (P.step k).left.value (P.prefixValues k.val k.isLt.le)

noncomputable def Computation.rightValue (P : Computation σ F) (k : Fin P.length) :
    MvPolynomial σ F :=
  (P.step k).right.value (P.prefixValues k.val k.isLt.le)

/-- `P` computes the family of expressions `E`: for each expression `e` of `E` there is a
variable `f` of the computation with `v(f) = e` (p. 430). -/
def Computation.Computes {ι : Type*} (P : Computation σ F) (E : ι → MvPolynomial σ F) : Prop :=
  ∀ i, ∃ k : Fin P.length, P.value k = E i

/-- Number of multiplication steps `a ← b * c` of a computation (every `*` step, including
multiplications by constants), as counted in Theorems 12.1 and 12.3. -/
def Computation.mulCount (P : Computation σ F) : ℕ :=
  (Finset.univ.filter (fun k : Fin P.length => (P.step k).op = Op.mul)).card

end AHU.ArithLB


