-- Prove2me | solution 1 for GlobalTheory.NormExact.IsExact.reads_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:47:00.088275+00:00
-- url     : https://prove2.me/submissions/0318e80d-5d49-4bdc-a93b-4d92f253b28d

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorIsThetaFunctionDefinitePairStatement
import Definitions.hex_3e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRealFixesFockMaximalMinorsStatement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsMixMaximalMinorFockVectorsUnitaryStatement
import Definitions.hex_73.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemL2OfContinuousAutomorphicStatement
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSumStatement
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_57.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardPositiveDefiniteHermitianSpaceRankStatement
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicEmbeddingStandardUnitaryGroupStatement
import Definitions.hex_58.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelOfStandardCongruenceLevelStatement
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVolumeOneMeasureDefiniteOpenCompactStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMeasureEqRelIndexSmulStatement
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormScaleCurveIdealStatement
import Definitions.hex_7c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfThetaModelCharacterStatement
import Definitions.hex_dc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasInfinityExponentOfFinitePartPowerStatement
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicThetaReadsCurveThetaFunctionStatement
import Definitions.hex_7c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockVacuumOfReadsGaussianEntireStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslationStatement
import Definitions.hex_4a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorMinorProductOriginEqPeriodsJetStatement
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModelStatement
import Definitions.hex_77.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelOfIsBlockLevel
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_d1.hex_d0.Thm_GlobalTheory_NormExact_IsExact_setup
import Theorems.hex_02.hex_e7.Thm_GlobalTheory_NormSum_Pair_even_mul
import Theorems.hex_ee.hex_15.Thm_GlobalTheory_NormSum_VacMove_vac_TT
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_a4.hex_c8.Thm_GlobalTheory_T_exists_adelicTheta_reads_curveThetaFunction
import Theorems.hex_68.hex_ff.Thm_GlobalTheory_T_movedThetaFunctions_read_of_movedVacuum_reads
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_T_weil_datum_finite_part_moves_vacuum_as_theta_model
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormExact
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} {P : Pair D cc δ t0 Q} {X : Data P} {r : D.host.E}
namespace GlobalTheory.NormExact
namespace IsExact
theorem _root_.solution (hI : GlobalTheory.NormSum.Inp D) (h : IsExact P X r) (x : Formalism.MainNotions.StandardLatticesGL3.GA D P.a) (y : Formalism.MainNotions.StandardLatticesGL3.GA D P.d)
    {G : VC D P.a P.d → ℂ} (hG : G ∈ TT D (tor0 D cc δ) P.a P.d) {f : WO X.A X.B → ℂ}
    (hf : Reads X.ψ X.θ X.rkA X.rkB cc δ r G f) :
    Reads X.ψ X.θ X.rkA X.rkB cc δ r (P.W.Om x y G) (X.om (X.ιA x, X.ιB y) f) := by
  obtain ⟨f₀, hf₀⟩ := GlobalTheory.T.exists_adelicTheta_reads_curveThetaFunction X.ψ X.θ X.A X.B X.rkA X.rkB cc δ r h.setup P.e0
    (GlobalTheory.NormSum.VacMove.vac_TT (GlobalTheory.InducedType.induced_type D).1 P.crv P.vac.1)
  have h1 := GlobalTheory.T.weil_datum_finite_part_moves_vacuum_as_theta_model X.ψ X.θ X.A X.B X.rkA X.rkB cc δ r h.setup P.e0 P.W X.χA X.χB X.om h.weil hI t0 P.pt0 P.even_mul
    P.vac h.chA h.chB x y _ _ (h.std.ptA x) (h.std.ptB y) f₀ hf₀
  have h2 := GlobalTheory.T.movedThetaFunctions_read_of_movedVacuum_reads X.ψ X.θ X.A X.B X.rkA X.rkB cc δ r h.setup P.e0 P.W X.χA X.χB X.om h.weil P.vac.1 x y _ _
    (h.std.ptA x) (h.std.ptB y) 1 f₀ hf₀ (by rwa [one_smul]) G hG f hf
  rwa [one_smul] at h2
end IsExact
end GlobalTheory.NormExact
