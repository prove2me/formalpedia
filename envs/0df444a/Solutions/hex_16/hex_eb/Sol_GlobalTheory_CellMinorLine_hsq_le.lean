-- Prove2me | solution 1 for GlobalTheory.CellMinorLine.hsq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:06:17.082594+00:00
-- url     : https://prove2.me/submissions/ab326b22-0603-4af9-9cf0-3c1c7c669f9e

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivityStatement
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRepStatement
import Definitions.hex_5c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapPairingBoundStatement
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusCommutesWithUnipotentStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Definitions.hex_10.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBoundStatement
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHyps
import Definitions.hex_51.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesAltBis
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingEqLeadingMinor
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Theorems.hex_94.hex_4c.Thm_GlobalTheory_CellMinorLine_pow_le_rpow
import Theorems.hex_1c.hex_cd.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Hsq
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLine
open GlobalTheory.BesselMove
variable {k r q0 : ℕ}
namespace GlobalTheory.CellMinorLine
theorem _root_.solution {b T CT M m : ℝ} {l : ℕ} (hb : 1 ≤ b) (hM : 0 ≤ M) (hr : (r : ℝ) + 1 ≤ m) (hl : (l : ℝ) ≤ m)
    (hT : T ≤ b ^ (CT * m)) :
    1 ≤ Hsq r T (b ^ M) ^ l ∧ Hsq r T (b ^ M) ^ l ≤ b ^ ((|CT| + 20 * M) * m ^ 2) := by
  have hm : 0 ≤ m := le_trans (by positivity) hr
  have h1 : 1 ≤ Hsq r T (b ^ M) :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (Real.one_le_rpow hb hM))
  refine ⟨one_le_pow₀ h1, ?_⟩
  have h2 : Hsq r T (b ^ M) ≤ b ^ ((|CT| + 20 * M) * m) := by
    have a1 : max 1 T ≤ b ^ (|CT| * m) := max_le (Real.one_le_rpow hb (by positivity))
      (hT.trans (Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right (le_abs_self _) hm)))
    have a2 : (b ^ M) ^ (20 * (r + 1)) ≤ b ^ (M * (20 * m)) :=
      pow_le_rpow hb (by positivity) le_rfl hM (by push_cast; linarith)
    calc Hsq r T (b ^ M) ≤ b ^ (|CT| * m) * b ^ (M * (20 * m)) := mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
  refine (pow_le_rpow hb (by linarith) h2 (by positivity) hl).trans (le_of_eq ?_)
  congr 1; ring
end GlobalTheory.CellMinorLine
