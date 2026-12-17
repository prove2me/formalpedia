-- Prove2me | solution 1 for GlobalTheory.BotSmallDict.vac_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:34:53.212897+00:00
-- url     : https://prove2.me/submissions/926632a2-2b14-4b02-8ced-17281aa3f5db

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicThetaReadsCurveThetaFunctionStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModelStatement
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_4a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorMinorProductOriginEqPeriodsJetStatement
import Definitions.hex_14.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaHFinIdlIncU
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_cd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharIntegrable
import Definitions.hex_f6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqUnitMulPeriodJets
import Definitions.hex_84.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqScaledThetaJets
import Definitions.hex_f4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSelfDualEColLatOne
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_7f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpace
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharFiniteIdeleEqHeckeCharValueStatement
import Definitions.hex_a4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedVacuaRatioAlgebraicUnitEveryPrimeStatement
import Definitions.hex_f4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuCharConductorExponentsPosProdModulusStatement
import Definitions.hex_9d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesCoprimeTwoQDStatement
import Definitions.hex_52.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfCosetIndicatorModIdealIsSchwartzBruhatHalfStatement
import Definitions.hex_69.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndicatorReadsNormPowerUnitVectorStatement
import Definitions.hex_4e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjIdealIndicatorUnitBlockTranslateReadsWeilOpeStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondUnitBlockCosetRootOfUnityStatement
import Definitions.hex_98.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalLevelMovesStandardPairSupportToUnit
import Definitions.hex_d9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetIffMaximalLevelCongruentConjIdealStatement
import Definitions.hex_a2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleNonzeroConstantSecond
import Theorems.hex_89.hex_87.Thm_GlobalTheory_BotSmallDict_vac_read
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_b0.hex_96.Thm_GlobalTheory_T_normalisedVacua_ratio_algebraicUnit_everyPrime
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.BotSmallDict
open GlobalTheory.BotFormula (IsFinPt)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {δ t0 : ℂ}
namespace GlobalTheory.BotSmallDict
theorem _root_.solution (hI : GlobalTheory.NormSum.Inp D) (hc : D.host.ccK = ⊤) (hset : Setup ψ θ S T ⊤ δ 1)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D ⊤ δ) t0)
    {LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {LT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hLS : IsStdLat LS) (hLT : IsStdLat LT) {vac : WO S T → ℂ} (hv : IsVacO ψ θ S T (fun _ => 1) (fun _ => 1) LS LT vac) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ {a d : ℕ} (hS : S.rank = a) (hT : T.rank = d) (e0 : VC D a d → ℂ), oddE0 D ⊤ δ t0 a d e0 → e0 ≠ 0 →
      ∃ ζ : ℂ, IsAlgUnit ζ ∧ Reads ψ θ hS hT ⊤ δ 1 ((κ * ζ) • e0) vac := by
  by_cases hex : ∃ e1 : VC D S.rank T.rank → ℂ, oddE0 D ⊤ δ t0 _ _ e1 ∧ e1 ≠ 0
  · obtain ⟨e1, h1, h0⟩ := hex
    obtain ⟨κ, hκ, hr⟩ := vac_read hc hset hLS hLT hv h1.1 h0
    refine ⟨κ, hκ, fun hS hT e0 he _ => ?_⟩
    subst hS hT
    obtain ⟨ζ, hζ, e⟩ := GlobalTheory.T.normalisedVacua_ratio_algebraicUnit_everyPrime hI hset.crv ht he h1
    exact ⟨ζ, hζ, by rwa [mul_smul, ← e]⟩
  · refine ⟨1, one_ne_zero, fun hS hT e0 he h0 => ?_⟩
    subst hS hT
    exact absurd ⟨e0, he, h0⟩ hex
end GlobalTheory.BotSmallDict
