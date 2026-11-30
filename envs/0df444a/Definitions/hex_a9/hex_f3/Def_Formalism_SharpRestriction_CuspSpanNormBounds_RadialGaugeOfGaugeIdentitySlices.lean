-- Prove2me | Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:27:09.170131+00:00
-- url     : https://prove2.me/theorems/a9f33b5e-f3ab-5647-8279-6b24c4c4abb4
-- title:
--   Radial Gauge Of Gauge Identity Slices
-- statement:
--   Definitions and structural lemmas for Radial Gauge Of Gauge Identity Slices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialGaugeOfGaugeIdentitySlices.lean

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarScaling
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e7.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaBOfComponents
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_cd.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RecursionWithDensities
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_67.hex_1a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_const
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_5f.hex_20.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_c8.hex_b8.Thm_Formalism_FourierDecayAlt_P_germExpansion_true
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_c1.hex_53.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_mulE
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_55.hex_21.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_const
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_c8.hex_7c.Thm_Formalism_MainNotions_S_GramWordSpace_IsRadQQd_rad
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_40.hex_05.Thm_P2M_Formalism_MainNotions_InterlacingSignCuts_Gm_stGerm_of_core__80b5d93a8b6d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
section PartSl1
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
section Head
variable (k j r' : ℕ)
def slMid (p : Fin (2 * (j + r') + k + 1)) : Prop := j ≤ p.val ∧ p.val < 2 * r' + k + 1 + j
def slMidS (v : Fin (2 * (j + r') + k + 1) → ℂ) : Prop := ∀ p, ¬ slMid k j r' p → v p = 0
def slDn (v : Fin (2 * (j + r') + k + 1) → ℂ) : Fin (2 * r' + k + 1) → ℂ := fun p => v (levPos k j r' p)
variable {k j r'}
variable (z z' : Fin (2 * (j + r') + k + 1) → ℂ) (h : Matrix (Fin j) (Fin j) ℂ)
  (g : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ)
end Head
end Formalism.MainNotions.BridgeLemma₅
end PartSl1
section PartSl2
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
def slicesOpen (Cs : ℝ) : Prop :=
  ∀ (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (j r' : ℕ) (hj : j + r' = Lt.r) (hd : Point ℂ j), Lt.Std → Lt.HC u u' →
    ((∀ b ∈ hd.1, b.2 = 1) →
    ∀ (h : Lt.Haar) (h' : (Lt.down j r' hj).Haar) (A : ℝ) (mm : ℕ) (F : Lt.GF), h.Ok → h'.Ok → Lt.CC A mm F →
      0 ≤ A / (Cs * ((Lt.r : ℝ) + 1) ^ 2) -
        Cs * (((2 * Lt.r + Lt.k0 + 2 : ℕ) : ℝ) ^ 2 + ((Lt.r : ℝ) + 1) * mm) →
      ∃ Fh : (Lt.down j r' hj).GF,
        (Lt.down j r' hj).CC (A / (Cs * ((Lt.r : ℝ) + 1) ^ 2) -
          Cs * (((2 * Lt.r + Lt.k0 + 2 : ℕ) : ℝ) ^ 2 + ((Lt.r : ℝ) + 1) * mm)) mm Fh ∧
        ∀ c : Fin r' → ℂ, (∀ a, c a ≠ 0) → ∀ μ ∈ UH (Hb (Lt.k0 + 1)),
          lJ (Lt.down j r' hj) h' Fh (bigCell (Lt.k0 + 1) r' c μ) =
            lJ Lt h F (headLt Lt j r' hj (ptMat hd) (bigCell (Lt.k0 + 1) r' c μ)))
end Formalism.MainNotions.BridgeLemma₅
end PartSl2
section PartSl3
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Formalism.MainNotions.S.GramWordSpace Matrix
def slicesOrbOpen (Cs : ℝ) : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (μsec : Sec k0) (j : ℕ) (hj : j ≤ r) (hd : Point ℂ j),
    L.c = cStd → (levOf L μsec).Std →
    ∀ (h' : (lev L μsec j hj).Haar) (A : ℝ) (mm : ℕ) (F : GFn L), h'.Ok → (levOf L μsec).CC A mm F →
      0 ≤ A / (Cs * ((r : ℝ) + 1) ^ 2) - Cs * (((2 * r + k0 + 2 : ℕ) : ℝ) ^ 2 + ((r : ℝ) + 1) * mm) →
      ∃ Fh : (lev L μsec j hj).GF,
        (lev L μsec j hj).CC (A / (Cs * ((r : ℝ) + 1) ^ 2) -
          Cs * (((2 * r + k0 + 2 : ℕ) : ℝ) ^ 2 + ((r : ℝ) + 1) * mm)) mm Fh ∧
        ((∃ ε : ℝ, 0 < ε ∧ SuppGe (levOf L μsec) ε F) → ∃ ε' : ℝ, 0 < ε' ∧ SuppGe (lev L μsec j hj) ε' Fh) ∧
        ∀ x ∈ (lev L μsec j hj).BD,
          lJ (lev L μsec j hj) h' Fh ((lev L μsec j hj).pt x) = sliceJ L μsec j hj F hd ((lev L μsec j hj).pt x)
end Formalism.MainNotions.BridgeLemma₅
end PartSl3
section PartT22
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Homog
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def tHom (T : (Matrix (Fin n) (Fin n) ℂ → E) → (Matrix (Fin n) (Fin n) ℂ → E)) : Prop :=
  ∀ (a : ℂ) (f : Matrix (Fin n) (Fin n) ℂ → E), T (a • f) = a • T f
end Homog
section Classes
end Classes
def SliceImg : Prop :=
  ∀ (L : Lev) (pb : Mat L.k0 (L.r + 1) → (L.Wp →L[ℂ] L.Wp)) (pb' : Mat L.k0 (L.r + 1) → (L.Wq →L[ℂ] L.Wq)),
    L.Std → (L.up pb pb').Std → L.Compat pb pb' → ∀ φ ∈ (L.up pb pb').Img, ∀ c : ℂ, c ≠ 0 →
      (fun y : Fin (L.r + 1) → ℂ => φ (Fin.cons c y)) ∈ L.Img
end Formalism.MainNotions.BridgeLemma₅
end PartT22
section PartT22b
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.MainNotions.BridgeLemma₅
end PartT22b
section PartBlk
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
section GlobalTheory
variable {k j r' : ℕ}
instance slMid_dec (p : Fin (2 * (j + r') + k + 1)) : Decidable (slMid k j r' p) :=
  inferInstanceAs (Decidable (_ ∧ _))
def blockEmbedding (o : Matrix (Fin (2 * (j + r') + k + 1)) (Fin (2 * (j + r') + k + 1)) ℂ)
    (g : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ) :
    Matrix (Fin (2 * (j + r') + k + 1)) (Fin (2 * (j + r') + k + 1)) ℂ := fun p q =>
  if hp : slMid k j r' p then
    (if hq : slMid k j r' q then g ⟨p.val - j, by have := hp.1; have := hp.2; omega⟩
      ⟨q.val - j, by have := hq.1; have := hq.2; omega⟩ else 0)
  else (if slMid k j r' q then 0 else o p q)
def slOut (o o' : Matrix (Fin (2 * (j + r') + k + 1)) (Fin (2 * (j + r') + k + 1)) ℂ) :
    Matrix (Fin (2 * (j + r') + k + 1)) (Fin (2 * (j + r') + k + 1)) ℂ := fun p q =>
  ∑ s, if slMid k j r' s then 0 else o p s * o' s q
variable (o o' : Matrix (Fin (2 * (j + r') + k + 1)) (Fin (2 * (j + r') + k + 1)) ℂ)
  (g g' : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ)
end GlobalTheory
end Formalism.MainNotions.BridgeLemma₅
end PartBlk
section PartLv
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
section Lv
variable {k j r' : ℕ}
end Lv
end Formalism.MainNotions.BridgeLemma₅
end PartLv
section PartHd
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Hd
variable {k r' : ℕ}
def hdF : Fin (2 * (1 + r') + k + 1) := ⟨0, by omega⟩
def hdL : Fin (2 * (1 + r') + k + 1) := ⟨2 * (1 + r') + k, by omega⟩
def hdC (c : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => c
variable (c : ℂ) (g : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ)
end Hd
end Formalism.MainNotions.BridgeLemma₅
end PartHd
section PartBc
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
variable {k r' : ℕ}
end Formalism.MainNotions.BridgeLemma₅
end PartBc
section PartSlI
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Cast
variable {k j r' R : ℕ}
def cM (hR : R = j + r') (M : Matrix (Fin (2 * (j + r') + k + 1)) (Fin (2 * (j + r') + k + 1)) ℂ) :
    Matrix (Fin (2 * R + k + 1)) (Fin (2 * R + k + 1)) ℂ :=
  fun p q => M (Fin.cast (by omega) p) (Fin.cast (by omega) q)
def cV (hR : R = j + r') (v : Fin (2 * (j + r') + k + 1) → ℂ) : Fin (2 * R + k + 1) → ℂ :=
  fun p => v (Fin.cast (by omega) p)
end Cast
section Cast1
variable {k r' R : ℕ}
end Cast1
end Formalism.MainNotions.BridgeLemma₅
end PartSlI
section PartSlJ
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.MainNotions.BridgeLemma₅
end PartSlJ
section PartRp
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
end Formalism.MainNotions.BridgeLemma₅
end PartRp
section PartWdAll
noncomputable section PartWd1
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
section WdAbstract
variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
def wdNice (D : Set (Fin m → ℂ)) (O : Op m E) : Prop :=
  LocalOn D O ∧ ∀ x ∈ D, O 0 x = 0
theorem wdNice.sum {D : Set (Fin m → ℂ)} {ι : Type*} (s : Finset ι) {O : ι → Op m E} (h : ∀ i ∈ s, wdNice D (O i)) :
    wdNice D (fun f => ∑ i ∈ s, O i f) :=
  ⟨fun φ ψ hφ x hx => by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).1 φ ψ hφ x hx,
   fun x hx => by
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2 x hx⟩
def wdNiceMod (D : Set (Fin m → ℂ)) {n : ℕ} (M : Mod m E n) : Prop :=
  (∀ α β, wdNice D (M.RR α β)) ∧ ∀ Y a b, wdNice D (M.TT Y a b)
def wdOff (w : Word) (Y : ℂ) : Prop :=
  ∀ l ∈ w, Y - (l.2 : ℂ) ≠ 1 ∧ (l.2 : ℂ) - Y ≠ 1
def wdCol (D : Set (Fin m → ℂ)) (O : Op m E) {n : ℕ} (M : Mod m E n) (Y : ℂ) : Prop :=
  ∀ (γ : AuxiliarySlotStates n) (f : (Fin m → ℂ) → E), ∀ x ∈ D, M.TT Y (0, γ) (0, e1s n) f x = if γ = e1s n then O f x else 0
def wdProd (Q : ℂ → Matrix (Fin 2) (Fin 2) (Op m E)) : Word → Op m E
  | [] => idOp
  | l :: w => fun φ => wdProd Q w (Q (l.2 : ℂ) 0 0 φ)
end WdAbstract
end Formalism.MainNotions.BridgeLemma₅
end PartWd1
noncomputable section PartWd2
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section WdZero
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Eop : Fin n → Fin n → (Matrix (Fin n) (Fin n) ℂ → E) → (Matrix (Fin n) (Fin n) ℂ → E)}
end WdZero
theorem wd_zero_mem_KKop (L : Lev) : (0 : L.GF) ∈ L.KKop := by
  refine ⟨⟨fun g₀ _ => ⟨Set.univ, 0, isOpen_univ, Set.mem_univ _, contDiffOn_const, fun _ _ _ => rfl⟩, ?_, ?_⟩,
    1, one_pos, fun g hg => absurd rfl hg⟩
  · intro g _ n _ n' _; simp
  · intro g _ h _ h' _; simp
theorem wd_B_zero (L : Lev) : L.B 0 = 0 := by
  funext x; simp [Lev.B, Btr]
end Formalism.MainNotions.BridgeLemma₅
end PartWd2
noncomputable section PartWd3
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
section WdScalars
variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
def wdPre (n : ℕ) : Word → List (Formalism.FourierDecayAlt.Wd.Letter ℂ ℕ)
  | [] => []
  | l :: Ls => ⟨l.1, Ls.length + n, (l.2 : ℂ)⟩ :: wdPre n Ls
def wdFac (Y : ℝ) : Word → ℝ
  | [] => 1
  | l :: w => wdFac Y w * (if l.1 then (Y - l.2 + 1) / (Y - l.2) else (l.2 - Y) / (l.2 - Y - 1))
end WdScalars
section WdKap
open Formalism.FourierDecayAlt.Wd
variable {S : Type}
def wdF (L : List (Formalism.FourierDecayAlt.Wd.Letter ℂ S)) (Y : ℂ) : ℂ := (L.map fun l => (Y - l.pt + 1) / (Y - l.pt)).prod
end WdKap
end Formalism.MainNotions.BridgeLemma₅
end PartWd3
noncomputable section PartWd4
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators
def stDualListOn (P : Word → Prop) (C Co Cd : ℝ) : Prop :=
  ∀ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), HypC L u u' I →
    ∀ R, L.IsRadQQ R → ∀ (h : L.Haar) (A : ℝ) (mm : ℕ), h.Ok →
    ∀ (w Ls : Word), P Ls → Big C L (Ls ++ w).length A mm → (∀ l ∈ Ls, l.1 = true) →
      (Ls ++ w).Pairwise (fun a b => 3 ≤ |a.2 - b.2|) →
      (∀ i : Fin (Ls ++ w).length, (∑ j : Fin (Ls ++ w).length,
        if j = i then 0 else 1 / |((Ls ++ w).get i).2 - ((Ls ++ w).get j).2|) ≤ Co) →
      (∀ l ∈ Ls, (L.wmod R (sCut u u' I) u u' w).q (l.2 : ℂ) ≠ 0) →
      L.PosOn (L.ImgK h A mm) (modL false (L.wmod R (sCut u u' I) u u' w) Ls).RR →
      ∀ x₁ x₂ : AuxiliarySlotStates (Ls ++ w).length → L.PF, (∀ α, x₁ α ∈ L.ImgK h A mm) → (∀ α, x₂ α ∈ L.ImgK h A mm) →
        Complex.normSq (L.form (JL (L.wmod R (sCut u u' I) u u' w).RR Ls) x₁ x₂) ≤
          Cd ^ Ls.length * (L.form (modL false (L.wmod R (sCut u u' I) u u' w) Ls).RR x₁ x₁).re *
            (L.form (modL true (L.wmod R (sCut u u' I) u u' w) Ls).RR x₂ x₂).re /
              (Ls.map fun l => ((L.wmod R (sCut u u' I) u u' w).q (l.2 : ℂ)).re).prod
end Formalism.MainNotions.BridgeLemma₅
end PartWd4
noncomputable section PartWd6
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def wdQQStable (L : Lev) : Prop := ∀ (Y : ℂ) (a b : Fin 2), ∀ J ∈ L.KKop, L.QQ Y a b J ∈ L.KKop
theorem wd_KKop_add (L : Lev) {J₁ J₂ : L.GF} (h₁ : J₁ ∈ L.KKop) (h₂ : J₂ ∈ L.KKop) : J₁ + J₂ ∈ L.KKop := by
  obtain ⟨⟨s₁, n₁, w₁⟩, ε₁, e₁, k₁⟩ := h₁
  obtain ⟨⟨s₂, n₂, w₂⟩, ε₂, e₂, k₂⟩ := h₂
  refine ⟨⟨fun g₀ hg => ?_, fun g hg n hn n' hn' => ?_, fun g hg h hh h' hh' => ?_⟩, min ε₁ ε₂, lt_min e₁ e₂,
    fun g hg => ?_⟩
  · obtain ⟨U₁, F₁, o₁, m₁, c₁, a₁⟩ := s₁ g₀ hg
    obtain ⟨U₂, F₂, o₂, m₂, c₂, a₂⟩ := s₂ g₀ hg
    exact ⟨U₁ ∩ U₂, F₁ + F₂, o₁.inter o₂, ⟨m₁, m₂⟩,
      (c₁.mono Set.inter_subset_left).add (c₂.mono Set.inter_subset_right),
      fun g hgU hgH => by simp [a₁ g hgU.1 hgH, a₂ g hgU.2 hgH]⟩
  · simp only [Pi.add_apply, n₁ g hg n hn n' hn', n₂ g hg n hn n' hn', smul_add]
  · simp only [Pi.add_apply, w₁ g hg h hh h' hh', w₂ g hg h hh h' hh', ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
  · by_cases h1 : J₁ g = 0
    · have h2 : J₂ g ≠ 0 := fun h2 => hg (by simp [h1, h2])
      exact le_trans (min_le_right _ _) (k₂ g h2)
    · exact le_trans (min_le_left _ _) (k₁ g h1)
theorem wd_B_add (L : Lev) (J₁ J₂ : L.GF) : L.B (J₁ + J₂) = L.B J₁ + L.B J₂ := by
  funext x
  by_cases hx : x ∈ BDom (L.k0 + 1) L.r L.z L.z' <;> simp [Lev.B, Btr, hx]
theorem wd_Img_zero (L : Lev) : (0 : L.PF) ∈ L.Img := ⟨0, wd_zero_mem_KKop L, (wd_B_zero L).symm⟩
theorem wd_Img_add (L : Lev) {φ ψ : L.PF} (h₁ : φ ∈ L.Img) (h₂ : ψ ∈ L.Img) : φ + ψ ∈ L.Img := by
  obtain ⟨J₁, k₁, rfl⟩ := h₁
  obtain ⟨J₂, k₂, rfl⟩ := h₂
  exact ⟨J₁ + J₂, wd_KKop_add L k₁ k₂, (wd_B_add L J₁ J₂).symm⟩
def wdPin (L : Lev) (O O' : L.POp) : Prop :=
  LocalOn L.BD O ∧ LocalOn L.BD O' ∧ ∀ φ ∈ L.Img, ∃ ψ ∈ L.Img, ∀ x ∈ L.BD, O φ x = ψ x ∧ O' φ x = ψ x
theorem wdPin.sum {L : Lev} {ι : Type*} [Fintype ι] {O O' : ι → L.POp} (h : ∀ i, wdPin L (O i) (O' i)) :
    wdPin L (fun f => ∑ i, O i f) (fun f => ∑ i, O' i f) := by
  refine ⟨fun φ ψ hφ x hx => ?_, fun φ ψ hφ x hx => ?_, fun φ hφ => ?_⟩
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (h i).1 φ ψ hφ x hx
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (h i).2.1 φ ψ hφ x hx
  · choose ψ hψ using fun i => (h i).2.2 φ hφ
    refine ⟨∑ i, ψ i, Finset.sum_induction _ (· ∈ L.Img) (fun _ _ => wd_Img_add L) (wd_Img_zero L) fun i _ => (hψ i).1,
      fun x hx => ?_⟩
    simp only [Finset.sum_apply]
    exact ⟨Finset.sum_congr rfl fun i _ => ((hψ i).2 x hx).1, Finset.sum_congr rfl fun i _ => ((hψ i).2 x hx).2⟩
def wdPinMod (L : Lev) {n : ℕ} (M M' : Mod (L.r + 1) L.Hom n) : Prop :=
  (∀ α β, wdPin L (M.RR α β) (M'.RR α β)) ∧ ∀ Y a b, wdPin L (M.TT Y a b) (M'.TT Y a b)
end Formalism.MainNotions.BridgeLemma₅
end PartWd6
noncomputable section PartWd8
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section WdHom
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Eop : Fin n → Fin n → (Matrix (Fin n) (Fin n) ℂ → E) → (Matrix (Fin n) (Fin n) ℂ → E)}
end WdHom
def wdHom (L : Lev) (O : L.POp) : Prop :=
  wdPin L O O ∧ ∀ (c : ℂ), ∀ φ ∈ L.Img, ∀ x ∈ L.BD, O (c • φ) x = c • O φ x
theorem wdHom.sum {L : Lev} {ι : Type*} [Fintype ι] {O : ι → L.POp} (h : ∀ i, wdHom L (O i)) :
    wdHom L (fun f => ∑ i, O i f) := by
  refine ⟨wdPin.sum fun i => (h i).1, fun c φ hφ x hx => ?_⟩
  simp only [Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).2 c φ hφ x hx
def wdHomMod (L : Lev) {n : ℕ} (M : Mod (L.r + 1) L.Hom n) : Prop :=
  (∀ α β, wdHom L (M.RR α β)) ∧ ∀ Y a b, wdHom L (M.TT Y a b)
end Formalism.MainNotions.BridgeLemma₅
end PartWd8
noncomputable section PartWd7
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
def wdS (Y : ℝ) (w : Word) : ℝ := (w.map fun l => 1 / |Y - l.2|).sum
end Formalism.MainNotions.BridgeLemma₅
end PartWd7
noncomputable section PartWd5
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryLevelOperators
def stCOpen (C : ℝ) : Prop := stC_module C ∧ stC_rrherm C ∧ stC_tele ∧ stC_dual C ∧ cuspSpanWaveCondition
end Formalism.MainNotions.BridgeLemma₅
end PartWd5
end PartWdAll
section PartLc
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.UnitaryLevelOperators Matrix
end Formalism.MainNotions.BridgeLemma₅
end PartLc
section PartFrAll
section PartFr1
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
def frPos (z : ℂ) : Prop := ∃ t : ℝ, 0 < t ∧ z = (t : ℂ)
def frFar (w : List (Bool × ℝ)) (t : ℝ) : Prop := ∀ a ∈ w, 1 < |t - a.2|
section Abstract
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ} (C : Ctx B r)
structure frQRec (q0 : ℂ → ℂ) : Prop where
  nil : ∀ Y, C.qw [] Y = q0 Y
  plus : ∀ (ya : ℝ) (w : List (Bool × ℝ)) (Y : ℂ),
    C.qw ((true, ya) :: w) Y = C.qw w Y * ((Y - (ya : ℂ)) + 1) / (Y - (ya : ℂ))
  minus : ∀ (yb : ℝ) (w : List (Bool × ℝ)) (Y : ℂ),
    C.qw ((false, yb) :: w) Y = C.qw w Y * ((yb : ℂ) - Y) / (((yb : ℂ) - Y) - 1)
variable {C}
end Abstract
end Formalism.MainNotions.BridgeLemma₅
end PartFr1
section PartFr2
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR Formalism.MainNotions.InterlacingSignCuts
end Formalism.MainNotions.BridgeLemma₅
end PartFr2
section PartFr3
namespace Formalism.MainNotions.BridgeLemma₅
open Polynomial Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.I
section Ring
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
noncomputable def frEv (Y : ℂ) : A[X] →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap ℂ A Y) (fun a => (Algebra.commutes Y a).symm)
theorem frEv_apply (Y : ℂ) (P : A[X]) : frEv Y P = P.eval₂ (RingHom.id A) (algebraMap ℂ A Y) := rfl
@[simp] theorem frEv_X (Y : ℂ) : frEv (A := A) Y X = algebraMap ℂ A Y := by simp [frEv_apply]
@[simp] theorem frEv_C (Y : ℂ) (a : A) : frEv Y (C a) = a := by simp [frEv_apply]
def frEx (f : Fin r → A) : ℕ → A := fun n => if h : n - 1 < r then f ⟨n - 1, h⟩ else 0
end Ring
end Formalism.MainNotions.BridgeLemma₅
end PartFr3
section PartFr4
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR Formalism.MainNotions.S.UnitaryLevelOperators Formalism.MainNotions.LevelRaisingOperators
open scoped ContDiff
section Transfer
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set (Fin m → ℂ)}
open Classical in

noncomputable def frOp (U : Set (Fin m → ℂ)) (a : Module.End ℂ (SmU U E)) : Op m E := fun φ =>
  if h : ContDiffOn ℝ ∞ φ U then
    (a ⟨U.indicator φ, h.congr (fun _ hy => Set.indicator_of_mem hy _), fun _ hy => Set.indicator_of_notMem hy _⟩).1
  else 0
end Transfer
section Level
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ}
variable (C : Ctx B r) (Γ : GCtx E r)
def frLev0Open (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop :=
  (∀ n (hn : n ≤ r), ∀ Y : ℂ,
    let u := Y + ((Γ.nV : ℂ) - 1) / 2
    Γ.cminor n hn u ∈ Γ.PolyInv ∧ Γ.Rad (Γ.cminor n hn u) (DnVn n hn Y 0) ∧
    (∀ hn1 : n + 1 ≤ r, Γ.Rad (Γ.cminor n hn u) (DnVn (n + 1) hn1 Y 1))) ∧
  (∀ Y : ℂ, ∃ Θ ∈ Γ.PolyInv, Γ.Rad Θ (Rhat r C.Q Y)) ∧
  (∀ l, SSnat (SS l) ∈ C.AA) ∧ (∀ Y : ℂ, R0 r B.T B.T' h Y ∈ C.AA) ∧
  (∀ Y : ℂ, NoPoleRho B Y →
    C.OpEq (R0 r B.T B.T' h Y)
      (mulE (xInvFib B.rhoP C.P Y) ∘ Rhat r C.Q Y -
        ∑ l, LevR.mulE (shInv B.rhoP C.P l Y) ∘ SSnat (SS l) ∘ Ahat r Y)) ∧
  (∀ Y : ℂ, NoPoleRho B Y →
    C.OpEq (mulE (xInvFib B.rhoP C.P Y) ∘ C.RhatV Y)
      (weightedMirrorLevelOperator r B.T B.T' (C.fstar h) Y +
        ∑ l, LevR.mulE (shInv B.rhoP C.P l Y) ∘ (mulF (fun x => Dr x / star (Dr x)) ∘ mulE (C.fstar (SS l))) ∘ AhatV r Y))
def frFrameROpen (okF : ℕ → Prop) (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E)
    (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop :=
  ∀ w : List (Bool × ℝ), Admissible B.I w →
    (okF w.length → ∀ φ ψ : (Fin w.length → Fin 2) → (Fin (r + 1) → ℂ) → E, (∀ s, φ s ∈ C.clsF) → (∀ s, ψ s ∈ C.clsF) →
      C.form (C.RR w) φ ψ = C.bsum (C.aapp (C.dM w) (C.aapp (C.F h SS w) φ)) (C.aapp (C.F h SS w) ψ)) ∧
    (∀ Y : ℂ, NoPoleRho B Y → OffPoles w Y →
      AEq C (C.amul (C.F h SS w) (C.TT w Y 1 1)) (C.amul (C.alm (mulF C.gg) (C.toAM (C.xM w Y))) (C.F h SS w)) ∧
      AEq C (C.amul (C.F h SS w) (C.TT w Y 1 0))
        (C.amul (C.alm (mulF C.gg) (C.toAM (C.xM w Y))) (C.amul (C.lfr h SS w Y) (C.F h SS w))) ∧
      (∀ s t, mulE (C.ee SS w Y s t) ∈ C.AA))
end Level
def frLevelOpen (C Cv C1 C2 : ℝ) : Prop :=
  ∀ (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r),
    HypC Lt u u' I → HypC (Lt.down Lt.r 0 hr) u u' I →
    ∀ R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp, (Lt.down Lt.r 0 hr).IsRadQQ R →
    ∃ (h : (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom) (SS : Fin Lt.k0 → (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom),
      (∀ (hh : (Lt.down Lt.r 0 hr).Haar) (A : ℝ) (mm : ℕ), hh.Ok → Big C Lt 0 A mm →
        stLevR (ctxR Lt u u' I hr R ((Lt.down Lt.r 0 hr).ImgK hh A mm)) h SS) ∧
      frLev0Open (ctx0 Lt u u' I hr R) (gctxOf Lt) (pullZ h) (fun l => pullZ (SS l)) ∧
      RulesOpen Lt h SS ∧
      stProd (ctx0 Lt u u' I hr R) Cv (pullZ h) (fun l => pullZ (SS l)) ∧
      (∀ (hh : (Lt.down Lt.r 0 hr).Haar) (A : ℝ) (mm : ℕ), hh.Ok →
        frFrameROpen (ctxR Lt u u' I hr R ((Lt.down Lt.r 0 hr).ImgK hh A mm)) (fun N => Big C Lt N A mm) h SS) ∧
      stFrameG (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img) (ctx0 Lt u u' I hr R) (Lt.liftDown Lt.r 0 hr)
        pullZ h SS ∧
      stRes (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img) C1 C2 SS
end Formalism.MainNotions.BridgeLemma₅
end PartFr4
section PartFr5
namespace Formalism.MainNotions.BridgeLemma₅
open Polynomial Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR Formalism.MainNotions.S.UnitaryLevelOperators
section Rat
variable {V : Type} [Ring V] [Algebra ℂ V]
theorem frEv_map (Y : ℂ) (p : ℂ[X]) : frEv Y (p.map (algebraMap ℂ V)) = algebraMap ℂ V (p.eval Y) := by
  rw [frEv_apply, Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_at_apply]
noncomputable def frPi (Γ : Finset ℂ) : ℂ[X] := ∏ γ ∈ Γ, (X - C γ)
theorem frPi_eval (Γ : Finset ℂ) (Y : ℂ) : (frPi Γ).eval Y = ∏ γ ∈ Γ, (Y - γ) := by
  simp [frPi, Polynomial.eval_prod]
def frSR (Γ : Finset ℂ) (f : ℂ → V) : Prop :=
  ∃ N : V[X], ∀ Y ∉ Γ, (∏ γ ∈ Γ, (Y - γ)) • f Y = frEv Y N
theorem frSR.add {Γ : Finset ℂ} {f g : ℂ → V} (h : frSR Γ f) (h' : frSR Γ g) : frSR Γ (fun Y => f Y + g Y) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact ⟨N + N', fun Y hY => by rw [smul_add, hN Y hY, hN' Y hY, map_add]⟩
theorem frSR.const (Γ : Finset ℂ) (a : V) : frSR Γ (fun _ => a) :=
  ⟨(frPi Γ).map (algebraMap ℂ V) * C a, fun Y _ => by
    rw [map_mul, frEv_map, frPi_eval, frEv_C, Algebra.smul_def]⟩
theorem frSR.sum {Γ : Finset ℂ} {ι : Type*} (s : Finset ι) {f : ι → ℂ → V} (h : ∀ i ∈ s, frSR Γ (f i)) :
    frSR Γ (fun Y => ∑ i ∈ s, f i Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using frSR.const Γ (0 : V)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Rat
section Ee
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ} (C : Ctx B r)
  (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E)
noncomputable def frGam (Γ0 : Finset ℂ) : List (Bool × ℝ) → Finset ℂ
  | [] => Γ0
  | a :: w => insert (a.2 : ℂ) (frGam Γ0 w)
variable {C SS}
end Ee
end Formalism.MainNotions.BridgeLemma₅
end PartFr5
section PartFr6
namespace Formalism.MainNotions.BridgeLemma₅
open Polynomial Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR Formalism.MainNotions.S.UnitaryLevelOperators Formalism.MainNotions.LevelRaisingOperators
section Res
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ} (C : Ctx B r)
def frLines : Prop :=
  ∀ x ∈ C.Dom, ∃ Sx : Finset B.Rho, (∀ ρ ∉ Sx, C.P ρ x = 0) ∧ ∀ ρ ∈ Sx, B.IsType ρ
variable {C}
variable (C)
def frResOpen (C1 C2 : ℝ) (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) : Prop :=
  ∀ w : List (Bool × ℝ), Admissible B.I w → Ctx.IsPlus w → (∀ a ∈ w, a.2 ∈ mid3 B) →
    (6 ≤ lenI B → (w.length : ℝ) ≤ lenI B →
      (∀ i : Fin w.length, (∑ j : Fin w.length, if j = i then 0 else 1 / |(w.get i).2 - (w.get j).2|) ≤ C1) →
      ∀ Y Y' : ℝ, Y ∈ mid3 B → Y' ∈ mid3 B → (∀ a ∈ w, 2 < |Y - a.2| ∧ 2 < |Y' - a.2|) →
      (w.map fun a => 1 / |Y - a.2|).sum ≤ C1 → (w.map fun a => 1 / |Y' - a.2|).sum ≤ C1 →
      ∀ x ∈ C.Dom, ∀ v : (Fin w.length → Fin 2) → E,
        wnormSq C (fun s ρ => C.cw w s ρ * C.xw w Y s ρ) x
            (fun s => ∑ t, (C.ee SS w Y s t x - C.ee SS w Y' s t x) (v t)) ≤
          (C2 * |Y - Y'| * ((B.k0 + 1 : ℝ) / lenI B + (w.map fun a => 1 / (|Y - a.2| * |Y' - a.2|)).sum)) ^ 2 *
            wnormSq C (fun s ρ => C.cw w s ρ * C.qw w Y / C.xw w ((Y : ℂ) + 1) s ρ) x v)
end Res
def frLevelOpen2 (C Cv C1 C2 : ℝ) : Prop :=
  ∀ (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r),
    HypC Lt u u' I → HypC (Lt.down Lt.r 0 hr) u u' I →
    ∀ R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp, (Lt.down Lt.r 0 hr).IsRadQQ R →
    ∃ (h : (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom) (SS : Fin Lt.k0 → (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom),
      (∀ (hh : (Lt.down Lt.r 0 hr).Haar) (A : ℝ) (mm : ℕ), hh.Ok → Big C Lt 0 A mm →
        stLevR (ctxR Lt u u' I hr R ((Lt.down Lt.r 0 hr).ImgK hh A mm)) h SS) ∧
      frLev0Open (ctx0 Lt u u' I hr R) (gctxOf Lt) (pullZ h) (fun l => pullZ (SS l)) ∧
      RulesOpen Lt h SS ∧
      stProd (ctx0 Lt u u' I hr R) Cv (pullZ h) (fun l => pullZ (SS l)) ∧
      (∀ (hh : (Lt.down Lt.r 0 hr).Haar) (A : ℝ) (mm : ℕ), hh.Ok →
        frFrameROpen (ctxR Lt u u' I hr R ((Lt.down Lt.r 0 hr).ImgK hh A mm)) (fun N => Big C Lt N A mm) h SS) ∧
      stFrameG (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img) (ctx0 Lt u u' I hr R) (Lt.liftDown Lt.r 0 hr)
        pullZ h SS ∧
      frResOpen (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img) C1 C2 SS
def frLinesAll : Prop :=
  ∀ (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r), HypC (Lt.down Lt.r 0 hr) u u' I →
    ∀ R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp, frLines (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img)
end Formalism.MainNotions.BridgeLemma₅
end PartFr6
section PartFr7
namespace Formalism.MainNotions.BridgeLemma₅
end Formalism.MainNotions.BridgeLemma₅
end PartFr7
section PartFr8
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.MainNotions
def LevelAdmissibleOpen (D : Formalism.BasicNotions.D7) (CB Ca : ℝ) : Prop :=
  RadialRules.adm1 D CB ∧ RadialRules.adm2 D CB ∧ RadialRules.adm5 D ∧ RadialRules.adm6 D ∧
    (RadialRules.RulesGauge D ∧ RadialRules.ResidueBoundAlt D Ca ∧ RadialRules.RulesCapelli D ∧ RadialRules.RadialRulesCombined D) ∧
    RadialRules.adm8 D ∧ RadialRules.adm9 D Ca ∧ RadialRules.adm10 D CB
end Formalism.MainNotions.BridgeLemma₅
end PartFr8
section PartFr9
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR Formalism.MainNotions.S.UnitaryLevelOperators
def frLinesU : Prop :=
  ∀ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), HypC L u u' I → ∀ x ∈ L.BD, ∀ ρ : Fin L.k0 → ℝ,
    L.lineP (L.pt x) ρ ≠ 0 → Interlace u ρ
end Formalism.MainNotions.BridgeLemma₅
end PartFr9
end PartFrAll
section PartLb1
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
end Formalism.MainNotions.BridgeLemma₅
end PartLb1
section PartLb2
open MeasureTheory
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
noncomputable def lbE (r : ℕ) : (Fin (r + 1) → ℂ) ≃ᵐ (Fin r → ℂ) × ℂ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) (Fin.last r)).trans MeasurableEquiv.prodComm
end Formalism.MainNotions.BridgeLemma₅
end PartLb2
section PartLb3
open MeasureTheory
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def abstractSettingExists : Prop :=
  ∀ L : Lev, L.Std → ∀ u u', L.HC u u' → ∀ h : L.Haar, h.Ok →
    ∃ D : Formalism.FourierDecayAlt.B.RealPlaceData (L.k0 + 1) L.r L.Wp L.Wq, D.z = L.z ∧ D.z' = L.z' ∧ D.π = L.π ∧ D.π' = L.π' ∧
      D.μW = h.μW ∧ D.μN = h.μN ∧ D.μW' = h.μW' ∧ D.μsec = L.μsec
def lbCCIncl (CB : ℝ) : Prop :=
  ∀ (L : Lev) (A : ℝ) (mm : ℕ), Big CB L 0 A mm →
    ∃ A' K : ℝ, 2 * ((2 * L.r + (L.k0 + 1) + 1 : ℕ) : ℝ) ^ 2 < A' ∧ ∀ (F : L.GF) (ν : ℝ), L.CC A mm F →
      (∀ w : List (Fin (2 * L.r + (L.k0 + 1) + 1) × Fin (2 * L.r + (L.k0 + 1) + 1)), w.length ≤ mm →
        ∀ g ∈ UH (Hpk (L.k0 + 1) L.r), (1 + Lev.matNorm g) ^ A * ‖L.Eword w F g‖ ≤ ν) →
      Formalism.FourierDecayAlt.B.CCle A' 5 F (K * ν)
end Formalism.MainNotions.BridgeLemma₅
end PartLb3
section PartLb4
open MeasureTheory
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def lbHaarUp : Prop :=
  (∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μ : Measure (Mt k r)), inWb k r z → 0 < Tz k r z →
    Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ → Formalism.FourierDecayAlt.B.IsHaarOn (UWset k r z) μ) ∧
  ∀ (k r : ℕ) (μ : Measure (Mt k r)), Formalism.MainNotions.S.IsHaarOn (Nset k r) μ → Formalism.FourierDecayAlt.B.IsHaarOn (Nset k r) μ
def lbRepOfHC : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (u : Fin k → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)), inWb k r z → 0 < Tz k r z →
    Formalism.MainNotions.S.IsHCTypeW k r z u π →
      IsCRepOn (UWset k r z) π ∧ (∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) ∧ ContinuousOn π (UWset k r z)
end Formalism.MainNotions.BridgeLemma₅
end PartLb4
section PartLb5
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
structure LemmaBOpen (CB : ℝ) : Prop where

  xi : Formalism.FourierDecayAlt.B.XiExists

  intNorm : Formalism.FourierDecayAlt.B2.IntNormB

  haarUp : lbHaarUp

  repOfHC : lbRepOfHC

  ccIncl : lbCCIncl CB

  adj : LemmaBAdj CB

  rad : LemmaBRad CB

  int : LemmaBInt CB
end Formalism.MainNotions.BridgeLemma₅
end PartLb5
section PartLb6
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
def lbPair (CB : ℝ) (L : Lev) (M : ℕ) (F F' : L.GF) : Prop :=
  ∃ (A : ℝ) (mm : ℕ), Big CB L M A mm ∧ L.CC A mm F ∧ L.CC A mm F' ∧ ∃ ε : ℝ, 0 < ε ∧ SuppGe L ε F ∧ SuppGe L ε F'
noncomputable def lbWave (L : Lev) (h : L.Haar) (s : ℂ) (F F' : L.GF) : ℂ :=
  lbeta L h (fun g => fsC s (Zhat (L.k0 + 1) L.r L.z L.z' g 0 0) • F g) F'
def lbSmoothStep (CB : ℝ) : Prop :=
  ∀ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), HypC L u u' I → 0 < L.r → ∀ h : L.Haar, h.Ok →
    ∀ (M : ℕ) (F F' : L.GF), lbPair CB L (M + 1) F F' →
      ∃ (N : ℕ) (G G' : Fin N → L.GF), (∀ i, lbPair CB L M (G i) (G' i)) ∧
        ∀ s : ℂ, s * lbWave L h s F F' = ∑ i, lbWave L h s (G i) (G' i)
def lbSmoothBase (CB : ℝ) : Prop :=
  ∀ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), HypC L u u' I → 0 < L.r → ∀ h : L.Haar, h.Ok →
    ∀ F F' : L.GF, lbPair CB L 0 F F' → ∃ C : ℝ, ∀ s : ℂ, ‖lbWave L h s F F'‖ ≤ C
end Formalism.MainNotions.BridgeLemma₅
end PartLb6
section PartLb7
open MeasureTheory
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
end Formalism.MainNotions.BridgeLemma₅
end PartLb7
section PartTaAll
section PartTa1
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.FourierDecayAlt.TA Formalism.MainNotions.InterlacingSignCuts
attribute [local instance] Classical.propDecidable
section Sets
variable (D : D7)
def taSg (Sg' : ℕ → ℕ → Finset D.host.E) : ℕ → ℕ → Finset D.host.E := fun i s => Sg' (i + s - 1) s
end Sets
section Axioms
variable {D : D7} {L : LatticeDataWithDual D} {Kd : KernelData D} (Lv : ℕ → AddSubgroup D.host.E)
end Axioms
def taKer0 (D : D7) (e : ℕ → ℝ) : KernelData D where
  K := fun i _ _ => if i = 0 then 1 else 0
  Th := fun _ _ _ _ _ => 0
  e := e
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa1
section PartTa2
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.InterlacingSignCuts
section Lattices
variable (D : D7)
def taLv (δ : D.host.E) (L : LatticeDataWithDual D) (i : ℕ) : AddSubgroup D.host.E where
  carrier := dualPsi D δ (L.La i 1)
  zero_mem' := fun c _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb c hc
    obtain ⟨z, hz⟩ := ha c hc
    obtain ⟨w, hw⟩ := hb c hc
    exact ⟨z + w, by rw [add_mul, add_div, map_add, hz, hw]; push_cast; ring⟩
  neg_mem' := by
    intro a ha c hc
    obtain ⟨z, hz⟩ := ha c hc
    exact ⟨-z, by rw [neg_mul, neg_div, map_neg, hz]; push_cast; ring⟩
variable {D}
structure SzPos (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) : Prop where
  x_pos : ∀ i v, 0 < szX D C1 C2 N T T' δ x i v
  l_pos : ∀ b s v, 0 < szL D C1 C2 N T T' δ x b s v
  p_pos : ∀ b v, 0 < szP D C1 C2 N T T' δ x b v
end Lattices
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa2
section PartTa3
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa3
section PartTa3b
open NumberField Finset Filter Topology
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.InterlacingSignCuts
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa3b
section PartTa4
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.FourierDecayAlt.TA Formalism.MainNotions.InterlacingSignCuts
attribute [local instance] Classical.propDecidable
def ThmAHyp (D : D7) (C : ℝ) (Kst : ℕ) (δ : D.host.E) (T T' : ℝ) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (Kd : KernelData D)
    (B : D.what₂.Tau → LocBessel D.R.k D.R.rS)
    (f : ∀ v, Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → ((B v).Wq →L[ℂ] (B v).Wp))
    (μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) : Prop :=
  4 ≤ Kst ∧ 1 ≤ D.host.v ∧ PsiAx D δ ∧ LatAx D δ L ∧ FrameAx D δ L B ∧ ArithAxF D L Kd ∧
    (∀ v, LocMatch D T T' (x v) (B v) ∧ IsKFinCoefH (B v).σ (f v) ∧
      IsSection D.R.k D.R.rS (B v).z (B v).z' (μsec v)) ∧
    (∀ v, InterlaceS (k_le_nS D) (x v).u (x v).lam ∧ InterlaceS (k_le_nS D) (x v).u' (x v).lam) ∧
    (∀ v, (x v).u ≠ (x v).u') ∧
    (∀ v, GapAtLeast (epsSH D.R) (x v).lam
      (C * (D.R.m : ℝ) ^ ((9 : ℝ) / 2) * (Nlet D Kst * (D.R.r : ℝ) ^ 2 + (D.R.r : ℝ) ^ 3))) ∧
    (∀ v, IsCutS (x v).u (x v).u' (Set.Icc (x v).a (x v).b)) ∧
    (∀ v, (x v).a ≤ (x v).a1 ∧ (x v).a1 ≤ (x v).b1 ∧ (x v).b1 ≤ (x v).b ∧
      Nlet D Kst ^ 3 / 2 ≤ (x v).b1 - (x v).a1) ∧
    (∀ v, C * ((D.R.k : ℝ) * Nlet D Kst * ((D.R.rS : ℝ) + 1) ^ 2 +
        Nlet D Kst ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2 + Nlet D Kst ^ 3) ≤ (x v).b - (x v).a)
def ThmAOpen (D : D7) (C C' C4 : ℝ) (Kst : ℕ) (Vm : ValMap D.R.k D.R.rS) : Prop :=
  ∀ (δ : D.host.E) (T T' : ℝ) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (Kd : KernelData D)
    (B : D.what₂.Tau → LocBessel D.R.k D.R.rS)
    (f : ∀ v, Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → ((B v).Wq →L[ℂ] (B v).Wp))
    (μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ),
    ThmAHyp D C Kst δ T T' x L Kd B f μsec → C' ≤ ThS D C C (Nlet D Kst) T T' δ x L →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Wv : Point D.host.E (D.R.rS + 1) → H),
      (∀ p q, ⟪Wv p, Wv q⟫_ℂ = ((Real.sqrt (ptWeightG D L.ρ T T' q.1) : ℝ) : ℂ) * ((Real.sqrt (ptWeightG D L.ρ T T' p.1) : ℝ) : ℂ) *
        ∏ v, hsInner (Vm.V (B v) (f v) (locBlocks D L.ρ v q.1)) (Vm.V (B v) (f v) (locBlocks D L.ρ v p.1))) ∧
      ∃ (Wd : Type) (_ : Fintype Wd) (len : Wd → ℕ) (Pat1 : Type) (pat1 : ℕ → D.host.E → Pat1)
        (pat3 : ℕ → ℕ → D.host.E → D.host.E → (D.what₂.Tau → Option Bool)) (Φ : ℝ → Wd → Pt D.host.E → H)
        (tr : ℝ → ℕ → Wd → Finset (Pt D.host.E) → (Pt D.host.E → Pt D.host.E → ℂ) → D.host.E → ℂ) (w0 : Wd) (jn : ℝ),
        (∀ eps : ℝ, 0 < eps → ∀ i ∈ Icc 1 (D.R.rS + 1),
          LevelEst len Kst (taData D L Kd (taLv D δ L)) (Φ eps) (tr eps i) (pat1 i) (pat3 i)
            (prof1 D C C (Nlet D Kst) T T' δ x Kst i) (prof3 D C C (Nlet D Kst) T T' δ x Kst i)
            (bdB D C C (Nlet D Kst) T T' δ x L C4 i) i) ∧
        (∀ w, len w ≤ 4 * Kst * (D.R.rS + 1) → Tendsto (fun eps => ‖Φ eps w []‖ ^ 2) (𝓝[>] 0) (𝓝 jn)) ∧
        len w0 = 0 ∧
        (∀ p, IsPt (D.R.rS + 1) p → ∀ᶠ eps in 𝓝[>] (0 : ℝ), Φ eps w0 p = Wv (ph (D.R.rS + 1) p)) ∧
        ENNReal.ofReal jn ≤ jNorm2One (fun v => (B v).Wq →L[ℂ] (B v).Wp) (fun _ => hsNormSq) D.R.k D.R.rS T T' L.κ
          (fun v p => (B v).J (f v) (bigCell D.R.k D.R.rS p.1 (μsec v p.2)))
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa4
section PartTa5
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.MainNotions.S
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa5
section PartTa6
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.InterlacingSignCuts
attribute [local instance] Classical.propDecidable
section Ultra
variable (D : D7)
variable {D}
end Ultra
end Formalism.MainNotions.BridgeLemma₅
end
end PartTa6
end PartTaAll
section PartA0
namespace Formalism.MainNotions.BridgeLemma₅
open Formalism.MainNotions Formalism.MainNotions.S
theorem PX_germ_of_core : ∃ C : ℝ, ∀ C₁ ≥ C, ∀ C₂ ≥ C, PX.germ C₁ C₂ :=
  InterlacingSignCuts.Gm.stGerm_of_core' Formalism.FourierDecayAlt.P.germExpansion_true
noncomputable def CGerm : ℝ := PX_germ_of_core.choose
structure OpenGroupStatements (CB Co Cd Cs : ℝ) : Prop where
  lemmaB : PX.lemmaB CB
  dualList : stDualListOn (fun Ls => Ls.length ≠ 1) CB Co Cd
  slices : slicesOpen Cs
  slicesOrb : slicesOrbOpen Cs
  smooth : PX.smooth CB
  lettersExist : PX.lettersExist
structure KnownLiterature : Prop where
  capEig : UnitaryLevelOperators.stCapEig
  markovMid : InterlacingSignCuts.VMarkovMid
  besselModel_unique : UnitaryLevelOperators.stJSZ
  qBranch : UnitaryLevelOperators.stQ_branch
  qWigner : UnitaryLevelOperators.stQ_wigner
  tensorDS : ∀ D, OnePlaceEstimates.adm18 D
  tensorDSd : ∀ D, OnePlaceEstimates.DualTranslationPrinciple D
  kTypes : ∀ D, OnePlaceEstimates.adm20 D
end Formalism.MainNotions.BridgeLemma₅
end PartA0


