-- Prove2me | solution 1 for GlobalTheory.FlagPoly.degFl_monomial_eq_zero_of_repeat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:39.038695+00:00
-- url     : https://prove2.me/submissions/24d6c317-a8af-4b80-ac35-9bffcc29830c

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOne
import Theorems.hex_4d.hex_2e.Thm_Formalism_DegreeFormula_PPowSum_permExp_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (m : (ι × Fin N) →₀ ℕ) (τ : ι) (a b : Fin N) (hab : a ≠ b) (h : m (τ, a) = m (τ, b)) :
    degFl ι N (monomial m (1 : ℝ)) = 0 := by
  unfold degFl
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  rw [coeff_monomial, if_neg, mul_zero]
  intro hm
  rw [hm, PPowSum.permExp_apply, PPowSum.permExp_apply] at h
  have h1 := (σ τ a).isLt
  have h2 := (σ τ b).isLt
  apply hab
  apply (σ τ).injective
  apply Fin.ext
  simp only at h
  omega
end GlobalTheory.FlagPoly
