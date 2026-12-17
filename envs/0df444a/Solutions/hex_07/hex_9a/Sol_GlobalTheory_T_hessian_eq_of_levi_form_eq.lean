-- Prove2me | solution 1 for GlobalTheory.T.hessian_eq_of_levi_form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:16.533998+00:00
-- url     : https://prove2.me/submissions/f34f4e1d-424f-4896-a66d-02a10be20085

import Mathlib
import Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianEqOfLeviFormEq
import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianEqOfLeviFormEqStatement
import Theorems.hex_39.hex_af.Thm_GlobalTheory_HessLevi_hessC_eq_of_levi_eq
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {φ ψ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}, ContDiffAt ℝ 2 ψ z → (∀ w, levi φ z w = levi ψ z w) → hessC φ z = hessC ψ z := by
  first | exact @GlobalTheory.HessLevi.hessC_eq_of_levi_eq | exact GlobalTheory.HessLevi.hessC_eq_of_levi_eq | (intros; apply GlobalTheory.HessLevi.hessC_eq_of_levi_eq <;> assumption)
end _root_.GlobalTheory.T
