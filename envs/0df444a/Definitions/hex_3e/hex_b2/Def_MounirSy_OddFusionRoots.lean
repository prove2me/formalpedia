-- Prove2me | Definitions.hex_3e.hex_b2.Def_MounirSy_OddFusionRoots
-- name    : MounirSy_OddFusionRoots
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:14:19.505166+00:00
-- url     : https://prove2.me/theorems/3eb26da3-2cc4-5895-a8bc-d526dbfe81f1
-- title:
--   Antidiagonal polynomials of Kimberling’s odd-number array
-- statement:
--   Let $b_{ij}=\sum_{t=0}^{\min(i,j)}(2(i-t)+1)(2(j-t)+1)$. The row polynomial is $P_n(X)=\sum_{k=0}^n b_{k,n-k}X^k$.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/007-odd-fusion/OddFusion.lean#L22-L274

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/007-odd-fusion/OddFusion.lean


import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OddFusion
open Finset Complex
open scoped ComplexConjugate
def oddTerm (i : ℕ) : ℂ := 2*(i:ℂ)+1
end OddFusion

namespace OddFusion
open Finset Complex
open scoped ComplexConjugate
def entry (a b : ℕ) : ℂ :=
  ∑ j ∈ range (min a b+1), oddTerm (a-j) * oddTerm (b-j)
end OddFusion

namespace OddFusion
open Finset Complex
open scoped ComplexConjugate
/-- The row as an element of the polynomial ring, with the same matrix entries. -/
noncomputable def rowPolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ range (n+1), Polynomial.C (entry k (n-k)) * Polynomial.X^k
end OddFusion

end


