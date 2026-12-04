-- Prove2me | solution 1 for GlobalTheory.AmpMoments.lintegral_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:02:23.523605+00:00
-- url     : https://prove2.me/submissions/cc13c5f1-c90e-40b3-a33d-460e561071a7

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_15.hex_74.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AbsOfRange
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowth
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepOnePlusDet
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOnOfSmoothOnH
import Definitions.hex_d9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBesselStatement
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacterStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_33.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesBesselGapStatement
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusCommutesWithUnipotentStatement
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesSumStatement
import Definitions.hex_1e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslate
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_8c.hex_9b.Thm_GlobalTheory_DualFRep_left_inv
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_UHContSmooth_left_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.AmpMoments
namespace GlobalTheory.AmpMoments
theorem _root_.solution {k r : ℕ} (ν : Measure (Mt k r)) (t : MatKR k r) (ht : IsUnit t.det)
    (F : Mt k r → ℝ≥0∞) :
    ∫⁻ y, F y ∂ν = ∫⁻ x, F (fun i j => (t * Matrix.of x) i j) ∂(ν.map fun x => fun i j => (t⁻¹ * Matrix.of x) i j) := by
  have hc : ∀ g : MatKR k r, Continuous fun x : Mt k r => (fun i j => (g * Matrix.of x) i j : Mt k r) := fun g =>
    (continuous_const.matrix_mul continuous_id : Continuous fun x : MatKR k r => g * x)
  let e : Mt k r ≃ₜ Mt k r :=
    { toFun := fun x => fun i j => (t⁻¹ * Matrix.of x) i j
      invFun := fun x => fun i j => (t * Matrix.of x) i j
      left_inv := fun x => (Matrix.mul_nonsing_inv_cancel_left t (Matrix.of x) ht :)
      right_inv := fun x => (Matrix.nonsing_inv_mul_cancel_left t (Matrix.of x) ht :)
      continuous_toFun := hc _
      continuous_invFun := hc _ }
  have := lintegral_map_equiv (μ := ν) (fun x => F (e.symm x)) e.toMeasurableEquiv
  refine Eq.trans ?_ this.symm
  exact lintegral_congr fun y => congrArg F (e.symm_apply_apply y).symm
end GlobalTheory.AmpMoments
