-- Prove2me | Definitions.hex_f2.hex_bc.Def_AHU_ArithLB_ActiveMulCount
-- name    : AHU_ArithLB_ActiveMulCount
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:57:03.779665+00:00
-- url     : https://prove2.me/theorems/f2bc47c8-68be-52be-a93a-f2d195e772bf
-- title:
--   Active multiplications and their number (§12.5)
-- statement:
--   Fix a set $S$ of input indeterminates (the $x_i$'s). A polynomial **involves** one of the indeterminates of $S$ if some monomial with nonzero coefficient contains it with positive exponent; it **is an element of $F$** if it is a constant polynomial. A multiplication step $f\leftarrow g*h$ of a computation is **active** if the value of one operand involves one of the indeterminates of $S$ and the value of the other operand is not an element of $F$. `activeMulCount S P` is the number of active multiplication steps of the computation $P$.
--
--   **Formalization Note.** For Theorem 12.2, $S$ is the set of the $x_j$'s, $S = \{x_1,\dots,x_p\}$, inside the inputs $a_1,\dots,a_n,x_1,\dots,x_p$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §12.5, Definition (active multiplication), p. 436

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation

/-!
# Active multiplications — AHU §12.5, p. 436

Aho, Hopcroft & Ullman (1974), §12.5, Definition (p. 436, PDF 445): "A multiplication is said to
be *active* if the value of one of the operands multiplied involves one of the indeterminates
`x_i` and the other operand is not an element of `F`."

The indeterminates `x_i` are those indexed by a set `S ⊆ σ` of inputs (for Theorem 12.2,
`S = range Sum.inr` inside `σ = Fin n ⊕ Fin p`). A polynomial *involves* `x_i` when `x_i` occurs
in some monomial with nonzero coefficient; it *is an element of `F`* when it is a constant
polynomial.
-/

namespace AHU.ArithLB

open MvPolynomial

variable {σ F : Type*} [CommRing F]

/-- The polynomial `f` involves one of the indeterminates indexed by `S`: some monomial of `f`
with nonzero coefficient has a positive exponent at some `i ∈ S`. -/
def InvolvesSome (S : Set σ) (f : MvPolynomial σ F) : Prop :=
  ∃ i ∈ S, ∃ m ∈ f.support, m i ≠ 0

/-- The polynomial `f` is an element of `F`, i.e. a constant polynomial. -/
def IsConstPoly (f : MvPolynomial σ F) : Prop :=
  ∃ c : F, f = C c

/-- Step `k` of `P` is an active multiplication with respect to the indeterminates `S` (p. 436):
it is a `*` step, and the value of one operand involves some `x_i`, `i ∈ S`, while the value of
the other operand is not an element of `F`. -/
def Computation.IsActiveMul (S : Set σ) (P : Computation σ F) (k : Fin P.length) : Prop :=
  (P.step k).op = Op.mul ∧
    ((InvolvesSome S (P.leftValue k) ∧ ¬ IsConstPoly (P.rightValue k)) ∨
      (InvolvesSome S (P.rightValue k) ∧ ¬ IsConstPoly (P.leftValue k)))

open Classical in
/-- Number of active multiplications of `P` with respect to the indeterminates `S`. -/
noncomputable def Computation.activeMulCount (S : Set σ) (P : Computation σ F) : ℕ :=
  (Finset.univ.filter (fun k : Fin P.length => P.IsActiveMul S k)).card

end AHU.ArithLB


