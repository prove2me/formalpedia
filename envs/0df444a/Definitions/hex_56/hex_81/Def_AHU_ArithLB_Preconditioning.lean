-- Prove2me | Definitions.hex_56.hex_81.Def_AHU_ArithLB_Preconditioning
-- name    : AHU_ArithLB_Preconditioning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:45.651081+00:00
-- url     : https://prove2.me/theorems/5681e024-711b-53b8-8e52-9d7e4a885bb5
-- title:
--   The general $n$th-degree polynomial $\sum_{i=0}^n a_ix^i$ and the multiplication count with preconditioning (§12.7)
-- statement:
--   The **general $n$th-degree polynomial** is $\sum_{i=0}^{n} a_i x^i\in F[a_0,\dots,a_n,x]$, with indeterminate coefficients $a_0,\dots,a_n$ and indeterminate $x$ (Examples 12.5, 12.9).
--
--   For a set $S$ of input indeterminates, `xMulCount S P` is the number of multiplication steps of the computation $P$ in which the value of at least one operand involves an indeterminate of $S$. With $S=\{x\}$ this is the count used under **preconditioning** (§12.7): multiplications in which neither operand involves $x$ — multiplications involving only coefficients (and constants) — are free.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §12.7 (preconditioning), pp. 442–443; Example 12.5, p. 432

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_f2.hex_bc.Def_AHU_ArithLB_ActiveMulCount

/-!
# Preconditioned multiplication count and the general `n`th-degree polynomial — AHU §12.7

Aho, Hopcroft & Ullman (1974), §12.7, pp. 442–443 (PDF 451–452). With preconditioning, "all
multiplications where neither term involves the variable" are obtained "for free"; Theorem 12.4
counts the multiplications of a computation "even if multiplications in computations involving
only coefficients are not counted".

`generalPoly F n = ∑_{i=0}^{n} a_i xⁱ` is the arbitrary `n`th-degree polynomial with
indeterminate coefficients `a_0, …, a_n` (`X (Sum.inl i)`) in the indeterminate `x`
(`X (Sum.inr ())`) — the problem of Examples 12.5 and 12.9. `xMulCount S P` is the number of
multiplication steps of `P` at least one of whose operand values involves an indeterminate of `S`;
multiplication steps in which neither operand involves `S` (multiplications involving only
coefficients and constants) are not counted.
-/

namespace AHU.ArithLB

open MvPolynomial

variable {σ F : Type*} [CommRing F]

/-- The general polynomial `∑_{i=0}^{n} a_i xⁱ` in `F[a_0, …, a_n, x]`, with coefficient
indeterminates `a_i = X (Sum.inl i)` and variable `x = X (Sum.inr ())` (Example 12.5, p. 432). -/
noncomputable def generalPoly (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin (n + 1) ⊕ Unit) F :=
  ∑ i : Fin (n + 1), X (Sum.inl i) * X (Sum.inr ()) ^ (i : ℕ)

open Classical in
/-- Number of multiplication steps of `P` in which the value of at least one operand involves an
indeterminate of `S`; multiplication steps whose operands both involve no indeterminate of `S`
are free (preconditioning, p. 442). -/
noncomputable def Computation.xMulCount (S : Set σ) (P : Computation σ F) : ℕ :=
  (Finset.univ.filter (fun k : Fin P.length =>
    (P.step k).op = Op.mul ∧
      (InvolvesSome S (P.leftValue k) ∨ InvolvesSome S (P.rightValue k)))).card

end AHU.ArithLB


