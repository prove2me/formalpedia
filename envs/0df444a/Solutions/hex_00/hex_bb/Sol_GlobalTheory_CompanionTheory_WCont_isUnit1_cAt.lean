-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WCont.isUnit1_cAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:35:34.802359+00:00
-- url     : https://prove2.me/submissions/25461370-22fb-4853-8faa-bad7db56fbe0

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Definitions.hex_74.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSmoothnessHypothesis
import Definitions.hex_81.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSmoothnessHypothesis
import Definitions.hex_2b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_cd.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaIntegralConvergence
import Definitions.hex_22.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialGaloisPlaceDegreeTwo
import Definitions.hex_eb.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerContinuity
import Theorems.hex_83.hex_32.Thm_GlobalTheory_CompanionTheory_WCont_isUnit1_localChar
import Theorems.hex_63.hex_d4.Thm_GlobalTheory_CompanionTheory_RankinQ_isUnit1_localChar
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WCont
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.WCont
theorem _root_.solution (c : HeckeCharacter K) (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal] :
    IsUnit1 (cAt c v w) :=
  ⟨(isUnit1_localChar c w).1.comp (Continuous.units_map _ (_root_.continuous_algebraMap (Qv v) (Kv K w))),
    fun x => (isUnit1_localChar c w).2 _⟩
end GlobalTheory.CompanionTheory.WCont
