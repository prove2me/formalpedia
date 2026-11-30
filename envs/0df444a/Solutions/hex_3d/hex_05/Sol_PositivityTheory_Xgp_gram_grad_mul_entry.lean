-- Prove2me | solution 1 for PositivityTheory.Xgp.gram_grad.mul_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:49.487233+00:00
-- url     : https://prove2.me/submissions/3128d0b2-81cf-46c8-8015-941b25bee53b

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
import Definitions.hex_04.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramGrad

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
theorem _root_.solution {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (hα : 0 ≤ α) (hA : ∀ p q, ‖A p q‖ ≤ α) (hB : ∀ p q, ‖B p q‖ ≤ β) (p : Fin l) (q : Fin n) :
    ‖(A * B) p q‖ ≤ m * (α * β) := by
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ j, ‖A p j * B j q‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, α * β := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hA p j) (hB j q) (norm_nonneg _) hα
    _ = _ := by simp
end PositivityTheory.Xgp.gram_grad
