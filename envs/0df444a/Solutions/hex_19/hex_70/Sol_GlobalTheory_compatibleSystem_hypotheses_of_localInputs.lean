-- Prove2me | solution 1 for GlobalTheory.compatibleSystem_hypotheses_of_localInputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:49:01.747488+00:00
-- url     : https://prove2.me/submissions/a486efb2-3ce8-48bc-ac69-19b8e8dcdaa2

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_82.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanInputsImply
import Definitions.hex_c2.hex_1b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HypA
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BesselMapUniqueOfBesselModelUniqueness
import Definitions.hex_d0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanInputsImplyStatement
import Definitions.hex_d9.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_CompatibleSystemHypothesesOfLocalInputs
import Theorems.hex_69.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sw
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_55.hex_91.Thm_Formalism_InvariantFactorPaths_PW_GlRel_sw
import Theorems.hex_81.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fd
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_46.hex_1b.Thm_GlobalTheory_DiscreteSeriesConsequences_of_classification
import Theorems.hex_60.hex_dd.Thm_GlobalTheory_Mass_massRatio_all_unramified_cmFields
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_1c.hex_89.Thm_GlobalTheory_Published_GlobalArtinReciprocity_principalIdealSt
import Theorems.hex_8f.hex_b5.Thm_GlobalTheory_Published_GlobalArtinReciprocity_rayClassFieldSt
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_14.hex_e1.Thm_GlobalTheory_Published_discreteSeriesUpqUnique_of_classification
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_15.hex_e8.Thm_GlobalTheory_discreteSeries_three_of_hypotheses
import Theorems.hex_7e.hex_51.Thm_GlobalTheory_rowsFinDim_link
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair
import Theorems.hex_29.hex_d5.Thm_PI_ScPiBuildW_Loc_LocFrame_we
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.CMCurveGoodOutsidePrimeSt → GlobalTheory.Published.WeberRayFieldSt → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.CasselmanWallach → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.DiscreteSeriesClassification → GlobalTheory.Published.DiscreteSeriesCoverExists → GlobalTheory.Published.FormalDegreeCompactDual → HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → _root_.GlobalTheory.Mem.Top.Bl.HypAAlt :=
fun ar cm we hm cd cw hf cl ce fd sw =>
  have c := GlobalTheory.DiscreteSeriesConsequences.of_classification cl
  have u : GlobalTheory.Published.DiscreteSeriesUpqUnique := GlobalTheory.Published.discreteSeriesUpqUnique_of_classification cl
  have d := GlobalTheory.discreteSeries_three_of_hypotheses ce c.2.2.2.2 u
  ⟨ar.rayClassFieldSt, ar.principalIdealSt, cm, hm, cd, cw, GlobalTheory.weilRepresentationUnitaryPair, c.2.2.1, hf, c.2.1, u,
    GlobalTheory.rowsFinDim_link, sw, c.2.2.2.2, fd, GlobalTheory.Mass.massRatio_all_unramified_cmFields,
    d.1, d.2.1, d.2.2, ar, we⟩
end GlobalTheory
