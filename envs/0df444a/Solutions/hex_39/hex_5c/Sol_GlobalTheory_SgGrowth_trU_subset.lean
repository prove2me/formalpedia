-- Prove2me | solution 1 for GlobalTheory.SgGrowth.trU_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:41:05.343765+00:00
-- url     : https://prove2.me/submissions/d5cbadbb-0bb3-4842-b424-dc4b161fbf72

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_SgGrowth_opn_add_le
import Theorems.hex_3e.hex_87.Thm_GlobalTheory_SgGrowth_norm_le_opn
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_SgInf_opn_mul_le
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_SgInf_opn_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
attribute [local instance] isAddHaarMeasure_volume_Mt
namespace GlobalTheory.SgGrowth
theorem _root_.solution {h : Mat k r} (hh : h ∈ GG k r) {R : ℝ} (hR : opn h ≤ R) :
    trU h ⊆ Metric.closedBall (0 : Mt k r) (5 / 4 * R) := by
  intro x hx
  have hx' : opn (Matrix.of x * h⁻¹ - 1) < 1 / 4 := hx
  have hu : IsUnit h.det := isUnit_det_of_mem_GG hh
  have e : (Matrix.of x : Mat k r) = (Matrix.of x * h⁻¹) * h := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have h1 : opn (Matrix.of x * h⁻¹ : Mat k r) ≤ 5 / 4 := by
    have := opn_add_le (Matrix.of x * h⁻¹ - 1) 1
    rw [sub_add_cancel, opn_one] at this; linarith
  rw [mem_closedBall_zero_iff]
  calc ‖x‖ ≤ opn (Matrix.of x) := norm_le_opn x
    _ = opn ((Matrix.of x * h⁻¹) * h) := congrArg opn e
    _ ≤ opn (Matrix.of x * h⁻¹) * opn h := opn_mul_le _ _
    _ ≤ 5 / 4 * R := mul_le_mul h1 hR (opn_nonneg _) (by norm_num)
end GlobalTheory.SgGrowth
