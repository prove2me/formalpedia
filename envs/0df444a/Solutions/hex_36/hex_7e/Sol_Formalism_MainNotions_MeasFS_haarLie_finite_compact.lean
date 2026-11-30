-- Prove2me | solution 1 for Formalism.MainNotions.MeasFS.haarLie_finite_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:30:49.066175+00:00
-- url     : https://prove2.me/submissions/1b9ec919-d7d1-44c3-9744-b99cb24e3542

import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Definitions.hex_4d.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_LieNUpper
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Theorems.hex_66.hex_d5.Thm_Formalism_MainNotions_MeasFS_hsN_cont
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_cf.hex_20.Thm_Formalism_MainNotions_BridgeCSB_continuous_expLie
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c0.hex_2c.Thm_Formalism_MainNotions_GrowthW_expUpper
import Theorems.hex_21.hex_6a.Thm_Formalism_MainNotions_GrowthW_hsN_nonneg
import Theorems.hex_78.hex_ef.Thm_Formalism_MainNotions_GrowthW_lieNUpper
import Theorems.hex_bf.hex_95.Thm_Formalism_MainNotions_GrowthW_norm_le_hsN
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_b6.hex_ac.Thm_PI_WUN_continuous_expLie
import Theorems.hex_2c.hex_ac.Thm_PI_WUN_lieN_of_lieE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.MeasFS
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.MeasFS
theorem _root_.solution (κ : ℝ≥0∞) (hκ : κ ≠ ⊤) (K : Set (Mt k r)) (hK : IsCompact K) :
    Formalism.MainNotions.S.haarLie (Nset k r) κ K < ⊤ := by
  obtain ⟨C, D, hD, hCD⟩ := Formalism.MainNotions.GrowthW.expUpper (2 * r + k + 1) (by omega)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (hsN_cont (k := k) (r := r)).continuousOn
  have hsub : (fun x : Formalism.MainNotions.S.lieE (Nset k r) =>
      (fun i j => NormedSpace.exp (Formalism.MainNotions.S.unrealify
        (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))) i j : Mt k r)) ⁻¹' K ⊆
      Metric.closedBall 0 (|C| * R ^ D) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    set X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
      Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) with hXdef
    have hX : Formalism.MainNotions.GrowthW.SUpper X := Formalism.MainNotions.GrowthW.lieNUpper k r X (PI.WUN.lieN_of_lieE _ x.2)
    have h1 := hCD X hX
    have hx0 : ‖(x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))‖ ≤
        Formalism.MainNotions.GrowthW.hsN X := Formalism.MainNotions.GrowthW.norm_le_hsN (k := k) (r := r) _
    have hxx : ‖x‖ = ‖(x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))‖ := rfl
    have hb0 := hR _ hx
    have he : Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ≤ R := by
      have e1 : Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ≤ ‖Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X)‖ := by
        rw [Real.norm_eq_abs]; exact le_abs_self _
      exact e1.trans hb0
    have he0 : 0 ≤ Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) := Formalism.MainNotions.GrowthW.hsN_nonneg _
    have hX0 : 0 ≤ Formalism.MainNotions.GrowthW.hsN X := Formalism.MainNotions.GrowthW.hsN_nonneg _
    have hp : Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ^ D ≤ R ^ D := Real.rpow_le_rpow he0 he hD.le
    have hp0 : 0 ≤ Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ^ D := Real.rpow_nonneg he0 D
    have hc1 : C * Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ^ D ≤ |C| * Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ^ D :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hp0
    have hc2 : |C| * Formalism.MainNotions.GrowthW.hsN (NormedSpace.exp X) ^ D ≤ |C| * R ^ D :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg C)
    rw [hxx]
    linarith
  unfold Formalism.MainNotions.S.haarLie
  rw [Measure.smul_apply, Measure.map_apply (PI.WUN.continuous_expLie (Nset k r)).measurable hK.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_lt_top hκ.lt_top ((measure_mono hsub).trans_lt measure_closedBall_lt_top)
end Formalism.MainNotions.MeasFS
