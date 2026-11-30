-- Prove2me | solution 1 for PositivityTheory.Xgp.gram_grad.triple_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:58:56.711414+00:00
-- url     : https://prove2.me/submissions/ccc008ce-88b3-4104-aaa9-3633067b8cea

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
import Definitions.hex_04.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramGrad
import Theorems.hex_3d.hex_05.Thm_PositivityTheory_Xgp_gram_grad_mul_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad
namespace PositivityTheory.Xgp.gram_grad
theorem _root_.solution {n k : ℕ} (U W : Matrix (Fin n) (Fin k) ℂ) (G : Matrix (Fin n) (Fin n) ℂ) (α β γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hU : ∀ p q, ‖U p q‖ ≤ α) (hG : ∀ p q, ‖G p q‖ ≤ β) (hW : ∀ p q, ‖W p q‖ ≤ γ)
    (p q : Fin k) : ‖(Uᴴ * G * W) p q‖ ≤ n * (n * (α * β) * γ) :=
  mul_entry _ _ _ _ (by positivity)
    (mul_entry _ _ _ _ hα (fun p q => by rw [conjTranspose_apply, norm_star]; exact hU q p) hG) hW p q
end PositivityTheory.Xgp.gram_grad
