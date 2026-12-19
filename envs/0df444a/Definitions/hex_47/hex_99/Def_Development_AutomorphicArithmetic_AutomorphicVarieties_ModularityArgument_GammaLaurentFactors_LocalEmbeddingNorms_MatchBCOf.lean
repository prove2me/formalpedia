-- Prove2me | Definitions.hex_47.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_MatchBCOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_MatchBCOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:46:29.665383+00:00
-- url     : https://prove2.me/theorems/47990f2d-ace3-5d49-a242-d29613fa72f3
-- title:
--   Match BCOf
-- statement:
--   Definitions and structural lemmas for Match BCOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/MatchBCOf.lean

import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_MatchIndOf
import Theorems.hex_76.hex_b7.Thm_Formalism_EigenvalueLevelCeiling_exists_bad
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6a.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x4_exists_over
import Theorems.hex_eb.hex_fd.Thm_Formalism_HC_Der_exists_over
import Theorems.hex_10.hex_94.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_congr
import Theorems.hex_54.hex_36.Thm_Formalism_HermitianLattices_Ext_L3_unitaryAbsoluteValueBounds_cnt_congr
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_06.hex_fe.Thm_Formalism_L2_Host_HChar_unrAt_iff
import Theorems.hex_6c.hex_a2.Thm_Formalism_L2_SG_Pf_G1_exists_over
import Theorems.hex_83.hex_6a.Thm_Formalism_MainNotions_GL3Columns_ClsInt_cnt_zero
import Theorems.hex_36.hex_38.Thm_Formalism_MainNotions_PlaneGram_TwistData_cnt_zero
import Theorems.hex_bc.hex_9e.Thm_Formalism_RankGapBounds_LocalQuadraticParts_pick
import Theorems.hex_fa.hex_e3.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_pick_spec
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_Biadditive_exists_over
import Theorems.hex_5e.hex_d7.Thm_GlobalTheory_CMVal_InhabK_exists_over
import Theorems.hex_30.hex_dd.Thm_GlobalTheory_CharVal_exists_over
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_HeckeSplit_unrAt_iff
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_HilbertRecip_exists_over
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_01.hex_03.Thm_GlobalTheory_InfAdeleCM_exists_over
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_cd.hex_df.Thm_GlobalTheory_LFun_IsEta_unrAt_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_Mem_Chr_CharModel_exists_over
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_Mem_Chr_HChar_unrAt_iff
import Theorems.hex_03.hex_a1.Thm_GlobalTheory_Mem_RayData_cnt_zero
import Theorems.hex_22.hex_85.Thm_GlobalTheory_Mem_Top_Inh_exists_over
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_Mem_Top_TwFin_exists_over
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_SelObstruction_finite_above
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_1f.hex_fe.Thm_GlobalTheory_SplitReps_exists_bad
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_67.hex_b1.Thm_GlobalTheory_UU_BiTransport_exists_over
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_8c.hex_a4.Thm_GlobalTheory_ZH_MinorModel_exists_over
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc UpperTheory.V.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL UpperTheory.Zero.LLC UpperTheory.V.Z.Inf
open GroundTheory.Global.SemiLocal
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace UpperTheory.V.Z.Gam
namespace BaseChangeTwists
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
def Key (sat : HeightOneSpectrum (𝓞 K) → Multiset ℂˣ → Prop) (satL : HeightOneSpectrum (𝓞 L) → Multiset ℂˣ → Prop)
    (u : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ w : PlacesOver L u, ∃ B, sat u B ∧ satL w.1 (B.map (· ^ fdeg w))
end BaseChangeTwists
end UpperTheory.V.Z.Gam


