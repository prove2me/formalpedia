-- Prove2me | solution 1 for GlobalTheory.GaugeSubLoc.norm_mul_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:21:23.20801+00:00
-- url     : https://prove2.me/submissions/6154ceac-d103-4120-9dd5-a3722338fdf2

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_60.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupSigmaFiniteUniqueStatement
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledIntegralOfDensityOneStatement
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartAlmostIsometricNearOneStatement
import Definitions.hex_f7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartSurjectiveNearOriginStatement
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptotic
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubLoc
variable {n : ℕ} {ε : Fin n → Bool}
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.GaugeSubLoc
theorem _root_.solution {θ : ℝ} (hθ : 1 < θ) (g Z : Matrix (Fin n) (Fin n) ℂ)
    (hg : ‖g - 1‖ < 1 - θ⁻¹) : ‖g * Z‖ ≤ θ * ‖Z‖ ∧ ‖Z‖ ≤ θ * ‖g * Z‖ := by
  have h1 : ‖g * Z - Z‖ ≤ (1 - θ⁻¹) * ‖Z‖ := by
    have : g * Z - Z = (g - 1) * Z := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [this]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg.le (norm_nonneg _))
  have h2 := abs_le.1 ((abs_norm_sub_norm_le (g * Z) Z).trans h1)
  have h3 : θ⁻¹ * θ = 1 := inv_mul_cancel₀ (by linarith)
  have h4 : 0 < θ⁻¹ := inv_pos.2 (by linarith)
  have h5 := norm_nonneg Z
  have h6 : 2 - θ⁻¹ ≤ θ := by nlinarith [sq_nonneg (θ - 1)]
  constructor
  · nlinarith
  · have : θ⁻¹ * ‖Z‖ ≤ ‖g * Z‖ := by linarith
    calc ‖Z‖ = θ * (θ⁻¹ * ‖Z‖) := by rw [← mul_assoc, mul_comm θ, h3, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
end GlobalTheory.GaugeSubLoc
