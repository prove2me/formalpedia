-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOne_proof_f33627b6b1be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:31.217427+00:00
-- url     : https://prove2.me/submissions/5d3e9f4f-7a81-47b2-bb31-7625c0fa354e

import Mathlib
import Definitions.hex_2c.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
import Definitions.hex_bb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_ea.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOne
import Theorems.hex_8b.hex_92.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_normSq_pow_mul_rpow_neg_7c0bf53c6cc0
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_mem_S_of_s_eq_zero_b74817e2ce94

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace DivisionDimOne
theorem _root_.solution (hNear : DivisionNearS.Statement)
    (hQuot : DivisionDimOneQuot.Statement) : DivisionDimOne.Statement := by
  intro T X Z φA hT F hF hfil
  obtain ⟨h, hh, rfl⟩ := hQuot T X Z hT _ hF.1 hfil
  refine ⟨h, ⟨hh, ?_⟩, rfl⟩
  have hN := hNear 1 T X Z φA le_rfl hT _ hF hfil ((T : ℝ) - 2) (by linarith)
  refine lt_of_le_of_lt ?_ hN
  have he1 : (T : ℝ) - 1 - ((T : ℝ) - 2) = 1 := by ring
  have he2 : -((T : ℝ) - 2 + 1) = -((T - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hT]; ring
  unfold topNormSq skodaNormSq chartIntegral
  refine Finset.sum_le_sum fun j _ => ?_
  refine lintegral_mono_ae ?_
  have hsub : volume.restrict (piece X.A j) ≪ volume.restrict (X.A.chart j).target :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono (fun y hy => hy.1) le_rfl)
  refine hsub.ae_le ?_
  refine (ae_restrict_iff' (X.A.chart j).open_target.measurableSet).mpr ?_
  have hfin : ((X.A.chart j) '' Z.S).Finite := Z.finite.image _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)] with y hy hyt
  have hxs : (X.A.chart j).symm y ∈ (X.A.chart j).source := (X.A.chart j).map_target hyt
  have hs0 : Z.s 0 j ((X.A.chart j).symm y) ≠ 0 := fun h0 =>
    hy ⟨_, mem_S_of_s_eq_zero Z hxs h0, (X.A.chart j).right_inv hyt⟩
  apply le_of_eq
  congr 1
  simp only [Fin.sum_univ_one, Pi.mul_apply, Pi.pow_apply, he1, he2, Nat.cast_one, one_mul]
  rw [← normSq_pow_mul_rpow_neg _ (h j ((X.A.chart j).symm y)) hs0 (T - 1)]
  ring
end DivisionDimOne
end GroundTheory.Heights₂.Heights.EffectiveHS
