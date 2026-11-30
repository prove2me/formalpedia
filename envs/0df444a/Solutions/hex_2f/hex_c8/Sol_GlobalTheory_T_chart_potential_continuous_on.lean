-- Prove2me | solution 1 for GlobalTheory.T.chart_potential_continuous_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:18:07.566416+00:00
-- url     : https://prove2.me/submissions/53bb10d2-7183-455c-a92d-3f261f313019

import Mathlib
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOn
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOnStatement
import Theorems.hex_de.hex_a8.Thm_GlobalTheory_ChartPsh_isPsh_chart_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (Θ : ReciprocityTheory.AnForm.M.LocPot Y) (u : Y → ℝ) (S : Set Y) (x : Y) (Φ : OpenPartialHomeomorph Y (Fin D → ℂ)), IsOpen S → ReciprocityTheory.AnForm.M.IsPotential A Θ → A.SmoothOn S u → GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.SumNonnegOn A Θ u S → ReciprocityTheory.AnForm.M.IsCompatChart A Φ → IsOpen (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) ∧ ContinuousOn (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) ∧ ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) ∧ ∀ κ : ℝ, ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) (fun w => max (2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) (-κ)) := by
  first | exact @GlobalTheory.ChartPsh.isPsh_chart_sum | exact GlobalTheory.ChartPsh.isPsh_chart_sum | (intros; apply GlobalTheory.ChartPsh.isPsh_chart_sum <;> assumption)
end _root_.GlobalTheory.T
