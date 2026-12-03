-- Prove2me | Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:45:47.789307+00:00
-- url     : https://prove2.me/theorems/842c802d-07aa-57ac-a2f7-32c787c5338b
-- title:
--   Big Cell Density
-- statement:
--   Definitions and structural lemmas for Big Cell Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_a6.hex_b5.Thm_Formalism_FourierDecayAlt_P_orbital_integral_converges
import Theorems.hex_6f.hex_f0.Thm_Formalism_FourierDecayAlt_P_ptPerm_spec
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_0a.hex_f2.Thm_P2M_Formalism_MainNotions_BridgeLemma__cal_expE_lie_fa9b04aa210a
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.QnWCellW.cN_val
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
noncomputable section
namespace Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def DensAt (CV : ℕ) : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq)
    (A ε : ℝ) (mm : ℕ) (F' : Formalism.FourierDecayAlt.B.Mat k r → (Wq →L[ℂ] Wp)) (γ : Formalism.FourierDecayAlt.B.Mat k r)
    (O : Formalism.FourierDecayAlt.C6.OrbData D γ),
    1 ≤ r → 0 < ε → (r : ℝ) * Formalism.FourierDecayAlt.C6.AV CV r (2 * r + k + 1) ≤ A → Formalism.FourierDecayAlt.C6.mmV CV r ≤ mm →
    Formalism.FourierDecayAlt.B.InCC A mm F' →
    (∀ g ∈ Formalism.FourierDecayAlt.B.GV k r, F' g ≠ 0 → ε ≤ Gf k r D.z D.z' g) →
    (∀ g ∈ Formalism.FourierDecayAlt.C6.bigPos D, Formalism.FourierDecayAlt.B.JF D F' g = 0) →
    Formalism.FourierDecayAlt.C6.IsRelevant D γ → 0 < Gf k r D.z D.z' γ → O.J F' = 0
def StandardBesselSetting : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (μsec : GramWordSpace.Sec k0), L.c = cStd →
    IsSection (k0 + 1) r L.z L.z' μsec → L.κN ≠ 0 → L.κN ≠ ⊤ →
    ∃ D : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq, D.z = L.z ∧ D.z' = L.z' ∧ D.π = L.π ∧ D.π' = L.π' ∧
      D.μW = L.μW ∧ D.μN = L.μN ∧ D.μW' = L.μW' ∧ D.μsec = μsec
def CCRight : Prop :=
  ∀ (k r : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (A : ℝ) (mm : ℕ)
    (F : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → E), 0 ≤ A → IsCC k r A mm F → ∀ m ≤ mm,
      Formalism.FourierDecayAlt.B.CkOn (m : ℕ∞) (Formalism.FourierDecayAlt.B.GV k r) F ∧ ∃ c : ℝ, ∀ v : List (Formalism.FourierDecayAlt.B.Mat k r),
        (∀ X ∈ v, Formalism.FourierDecayAlt.B.unitLie k r X) → v.length ≤ m →
          ∀ g ∈ Formalism.FourierDecayAlt.B.GV k r, Formalism.FourierDecayAlt.B.gN g ^ A * ‖Formalism.FourierDecayAlt.B.Rw v F g‖ ≤ c
def BigCellJ : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq)
    (A : ℝ) (mm : ℕ) (F : Formalism.FourierDecayAlt.B.Mat k r → (Wq →L[ℂ] Wp)),
    (r = 0 ∨ 2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 < A) → Formalism.FourierDecayAlt.B.InCC A mm F →
    (∀ q : (Fin r → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) → Tz k r D.z * Tz k r D.z' < Complex.normSq q.2 →
      Formalism.FourierDecayAlt.B.JF D F (bigCell k r q.1 (D.μsec q.2)) = 0) →
    ∀ g ∈ Formalism.FourierDecayAlt.C6.bigPos D, Formalism.FourierDecayAlt.B.JF D F g = 0
def OrbTie : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (D : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq),
    L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ → D.z = L.z → D.z' = L.z' → D.π = L.π → D.π' = L.π' → D.μW = L.μW →
    D.μN = L.μN → D.μW' = L.μW' →
    ∀ (γ : Point ℂ (r + 1)) (g : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ)
      (μR : Measure (Mt (k0 + 1) r)) (ν : Measure (PairSp (k0 + 1) r)),
      0 < ThB.Gpt (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') γ →
      IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν →
        ∃ O : Formalism.FourierDecayAlt.C6.OrbData D g, ∀ F, O.J F = OrbInt L F g ν
def GTie : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Point ℂ (r + 1))
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ),
    g ∈ UH (Hpk k r) → Zhat k r z z' g = ptMat γ → Gf k r z z' g = ThB.Gpt (Tz k r z) (Tz k r z') γ
def KappaEdge : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r), L.c = cStd → L.κN = 0 ∨ L.κN = ⊤ →
    ∀ (F : GramWordSpace.GFn L) (γ : Point ℂ (r + 1)) (g : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ)
      (μR : Measure (Mt (k0 + 1) r)) (ν : Measure (PairSp (k0 + 1) r)),
      IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν → OrbInt L F g ν = 0
def KappaTop : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r), L.c = cStd → L.κN = ⊤ →
    ∀ (F : GramWordSpace.GFn L) (γ : Point ℂ (r + 1)) (g : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ)
      (μR : Measure (Mt (k0 + 1) r)) (ν : Measure (PairSp (k0 + 1) r)),
      IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν → OrbInt L F g ν = 0
def LevelOneB (D : D7) (CB : ℝ) : Prop := D.R.rS = 0 → OnePlaceEstimates.PositivityTheoremP D CB
def InPair {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (p : PairSp (k0 + 1) r) : Prop :=
  Matrix.of p.1.1 ∈ UWset (k0 + 1) r L.z ∧ Matrix.of p.1.2 ∈ Nset (k0 + 1) r ∧
    Matrix.of p.2.1 ∈ UWset (k0 + 1) r L.z' ∧ Matrix.of p.2.2 ∈ Nset (k0 + 1) r
theorem pairSp_borel (k r : ℕ) : BorelSpace (PairSp k r) := by
  have : SecondCountableTopology (Mt k r × Mt k r) := inferInstance
  have : SecondCountableTopologyEither (Mt k r × Mt k r) (Mt k r × Mt k r) := inferInstance
  have : BorelSpace (Mt k r × Mt k r) := inferInstance
  exact Prod.borelSpace
attribute [local instance] pairSp_borel
theorem pairSpMt_borel (k r : ℕ) : BorelSpace (PairSp k r × Mt k r) := by
  have : SecondCountableTopology (PairSp k r) := inferInstance
  have : SecondCountableTopologyEither (PairSp k r) (Mt k r) := inferInstance
  exact Prod.borelSpace
attribute [local instance] pairSpMt_borel
def RootHaar : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (γ : Point ℂ (r + 1))
    (g : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ) (μR : Measure (Mt (k0 + 1) r)),
    L.c = cStd → 0 < ThB.Gpt (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') γ → IsPtRep L γ g → IsRelStab L g →
      IsRootMeas L γ g μR → Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.C6.Rset g) μR
def CellRepl : Prop :=
  ∀ (D : D7) (k0 : ℕ), k0 + 1 = D.R.k → ∀ (L : LocBessel (k0 + 1) D.R.rS) (μsec : GramWordSpace.Sec k0),
    L.c = cStd → IsSection (k0 + 1) D.R.rS L.z L.z' μsec →
    ∀ (γ : Point ℂ (D.R.rS + 1)) (o : ℕ) (dP : ℝ) (Θ : GramWordSpace.GFn L → GramWordSpace.GFn L),
      OnePlaceEstimates.IsCellOpAt (GramWordSpace.levOf L μsec) (OnePlaceEstimates.endsC 0 γ.1) o dP Θ → GramWordSpace.RadZeroC (GramWordSpace.levOf L μsec) o Θ →
      ∀ A : ℝ, ∀ F : GramWordSpace.GFn L, (∀ mm : ℕ, IsCC (k0 + 1) D.R.rS (A - 3 * ((D.R.rS : ℝ) + 1) * mm) mm F) → ∀ ε : ℝ, 0 < ε →
        SuppGe (GramWordSpace.levOf L μsec) ε F →
        ∃ F' : GramWordSpace.GFn L,
          (∀ mm : ℕ, IsCC (k0 + 1) D.R.rS (A - dP - 3 * ((D.R.rS : ℝ) + 1) * ((mm : ℝ) + o)) mm F') ∧
          SuppGe (GramWordSpace.levOf L μsec) ε F' ∧
          (∀ q : (Fin D.R.rS → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) →
            Tz (k0 + 1) D.R.rS L.z * Tz (k0 + 1) D.R.rS L.z' < Complex.normSq q.2 →
            L.J F' (bigCell (k0 + 1) D.R.rS q.1 (μsec q.2)) = 0) ∧
          ∀ (g : Matrix (Fin (2 * D.R.rS + (k0 + 1) + 1)) (Fin (2 * D.R.rS + (k0 + 1) + 1)) ℂ)
            (μR : Measure (Mt (k0 + 1) D.R.rS)) (ν : Measure (PairSp (k0 + 1) D.R.rS)),
            0 < ThB.Gpt (Tz (k0 + 1) D.R.rS L.z) (Tz (k0 + 1) D.R.rS L.z') γ →
            IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν →
              OrbInt L (Θ F) g ν = OrbInt L F' g ν
def LevelOneA (D : D7) (CB : ℝ) : Prop := D.R.rS = 0 → OnePlaceEstimates.FrameIntegrationFormula D CB
def TieForms : Prop :=
  ∃ C₀ : ℝ, ∀ (D : D7) (k0 : ℕ) (X : GramWordSpace.Dat D k0) (CB : ℝ), C₀ ≤ CB → OnePlaceEstimates.StdShort X CB →
    (∀ v, (X.B v).κN ≠ 0 ∧ (X.B v).κN ≠ ⊤) → ∀ v : D.what₂.Tau,
    ∃ (T : Formalism.FourierDecayAlt.D.LevTower (k0 + 1) D.R.rS (X.B v).Wp (X.B v).Wq) (ω : ∀ j : ℕ, Point ℂ j → ℝ),
      Formalism.FourierDecayAlt.D.TowerNormalised T ∧ T.base.z = (X.B v).z ∧ T.base.z' = (X.B v).z' ∧ T.base.π = (X.B v).π ∧
      T.base.π' = (X.B v).π' ∧ T.base.μsec = X.μsec v ∧ (∀ j p, 0 < ω j p) ∧
      ∀ (χ : ℝ → ℝ), IsCutoff χ → ∀ ε : ℝ, 0 < ε →
      ∀ (j : ℕ) (hj : j ≤ D.R.rS) (w : Word), w.length ≤ OnePlaceEstimates.NS D → ∀ (p p' : Point ℂ j),
        X.gramLow v j hj w (X.Fv χ ε v) p p' =
          ((ω j p * ω j p' : ℝ) : ℂ) * Formalism.FourierDecayAlt.D.RRplace T ((X.sg v : ℝ) : ℂ) (fun _ => 0) 1 (fun _ _ _ _ => 0)
            (X.Fv χ ε v) j w (p.1.map Prod.swap) (p'.1.map Prod.swap)
def FirstAdmissibilityFiniteKappa (D : D7) (CV : ℝ) : Prop :=
  ∀ (k0 : ℕ) (_hk : k0 + 1 = D.R.k) (L : LocBessel (k0 + 1) D.R.rS) (μsec : GramWordSpace.Sec k0),
    L.c = cStd → L.κN ≠ ⊤ → IsSection (k0 + 1) D.R.rS L.z L.z' μsec →
    ∀ (γ : Point ℂ (D.R.rS + 1)) (o : ℕ) (dP : ℝ) (Θ : GramWordSpace.GFn L → GramWordSpace.GFn L),
      OnePlaceEstimates.IsCellOpAt (GramWordSpace.levOf L μsec) (OnePlaceEstimates.endsC 0 γ.1) o dP Θ → GramWordSpace.RadZeroC (GramWordSpace.levOf L μsec) o Θ →
      ∀ A : ℝ,
        (D.R.rS : ℝ) * (CV * ((D.R.rS : ℝ) ^ 3 * D.R.r + (D.R.r : ℝ) ^ 2 + (D.R.rS : ℝ) ^ 4)) ≤
          A - dP - 3 * ((D.R.rS : ℝ) + 1) * (CV * ((D.R.rS : ℝ) ^ 2 + 1) + o) →
        CV * ((D.R.rS : ℝ) + 1) ^ 2 * ((o : ℝ) + (D.R.rS : ℝ) * D.R.r + 1) ≤ A - 3 * ((D.R.rS : ℝ) + 1) * o →
        ∀ F : GramWordSpace.GFn L, (∀ mm : ℕ, IsCC (k0 + 1) D.R.rS (A - 3 * ((D.R.rS : ℝ) + 1) * mm) mm F) → ∀ ε : ℝ, 0 < ε →
          SuppGe (GramWordSpace.levOf L μsec) ε F →
        ∀ (g : ThB.Mx (k0 + 1) D.R.rS) (μR : Measure (Mt (k0 + 1) D.R.rS)) (ν : Measure (PairSp (k0 + 1) D.R.rS)),
          0 < ThB.Gpt (Tz (k0 + 1) D.R.rS L.z) (Tz (k0 + 1) D.R.rS L.z') γ →
          IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν → OrbInt L (Θ F) g ν = 0
def SecondAdmissibilityFiniteKappa (D : D7) (CB : ℝ) : Prop :=
  ∀ (k0 : ℕ) (_hk : k0 + 1 = D.R.k) (L : LocBessel (k0 + 1) D.R.rS) (μsec : GramWordSpace.Sec k0),
    L.c = cStd → L.κN ≠ ⊤ → IsSection (k0 + 1) D.R.rS L.z L.z' μsec →
    ∀ (A : ℝ) (mm : ℕ), Big CB (GramWordSpace.levOf L μsec) 0 A mm →
    ∀ F : GramWordSpace.GFn L, IsCC (k0 + 1) D.R.rS A mm F → ∀ ε : ℝ, 0 < ε → SuppGe (GramWordSpace.levOf L μsec) ε F →
      (∀ q : (Fin D.R.rS → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) →
        Tz (k0 + 1) D.R.rS L.z * Tz (k0 + 1) D.R.rS L.z' < Complex.normSq q.2 →
        L.J F (bigCell (k0 + 1) D.R.rS q.1 (μsec q.2)) = 0) →
      ∀ (γ : Point ℂ (D.R.rS + 1)) (g : ThB.Mx (k0 + 1) D.R.rS) (μR : Measure (Mt (k0 + 1) D.R.rS))
        (ν : Measure (PairSp (k0 + 1) D.R.rS)),
        0 < ThB.Gpt (Tz (k0 + 1) D.R.rS L.z) (Tz (k0 + 1) D.R.rS L.z') γ →
        IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν → OrbInt L F g ν = 0
def c3 : ℝ := Classical.choose Formalism.FourierDecayAlt.P.orbital_integral_converges
def A0 (k r : ℕ) : ℝ := c3 * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1)
def TopLevelBesselStatement : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq)
    (ν' : Fin (2 * r + (k0 + 1) + 1) → ℂ) (m₀ : Formalism.FourierDecayAlt.B.Mat (k0 + 1) r),
    L.c = cStd → 0 < L.κN → L.κN ≠ ⊤ → Ds.z = L.z → Ds.z' = L.z' → Ds.π = L.π → Ds.π' = L.π' →
    Ds.μW = L.μW → Ds.μN = L.μN → Ds.μW' = L.μW' → Formalism.FourierDecayAlt.D.IsBaseFrame Ds ν' m₀ →
    ∃ c : List ℕ → ℝ, (∀ s, 0 < c s) ∧
      ∀ (F : ThB.Mx (k0 + 1) r → (L.Wq →L[ℂ] L.Wp)) (γ : Point ℂ (r + 1)), IsKFinCoefH L.σ F →
        Formalism.FourierDecayAlt.B.InCC (A0 (k0 + 1) r) 1 F →
        0 < ThB.Gpt (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') γ → (∃ g, IsPtRep L γ g ∧ IsRelStab L g) →
        ThB.orbSq L F γ = ENNReal.ofReal (c (γ.1.map Prod.snd) *
          (Formalism.FourierDecayAlt.B.hsInner (Formalism.FourierDecayAlt.D.vecV Ds ν' m₀ F (γ.1.map Prod.swap))
            (Formalism.FourierDecayAlt.D.vecV Ds ν' m₀ F (γ.1.map Prod.swap))).re)
theorem isLocPt_swap {r : ℕ} (γ : Point ℂ (r + 1)) : Formalism.FourierDecayAlt.D.IsLocPt (γ.1.map Prod.swap) (r + 1) := by
  obtain ⟨l, hl, hs⟩ := γ
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact ⟨(hl x hx).2, (hl x hx).1⟩
  · simp only [Formalism.FourierDecayAlt.D.ptSize, List.map_map]
    have e : (Prod.fst ∘ Prod.swap : ℂ × ℕ → ℕ) = Prod.snd := rfl
    rw [e]
    exact hs
def bI : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: ss, p => if p < s then 0 else 1 + bI ss (p - s)
def pc (r : ℕ) (s : List ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter fun q => q.1 < q.2 ∧ bI s q.1.val = bI s q.2.val).card
def RootMeasOfMuR : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq) (γ : Point ℂ (r + 1))
    (g : ThB.Mx (k0 + 1) r) (hp : Formalism.FourierDecayAlt.D.IsLocPt (γ.1.map Prod.swap) (r + 1)),
    L.c = cStd → Ds.z = L.z → Ds.z' = L.z' → g ∈ Formalism.FourierDecayAlt.B.GV (k0 + 1) r →
    Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.D.ptMatN (γ.1.map Prod.swap) (r + 1) →
    IsRootMeas L γ g (ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card) •
      Formalism.FourierDecayAlt.D.muR Ds g (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm (γ.1.map Prod.swap)))
def QuotExists : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (γ : Point ℂ (r + 1)) (g : ThB.Mx (k0 + 1) r) (μR : Measure (Mt (k0 + 1) r)),
    L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ → IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR →
    ∃ ν : Measure (PairSp (k0 + 1) r), IsOrbQuot L g μR ν
def CutKFin : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq) (γ : Point ℂ (r + 1))
    (g : ThB.Mx (k0 + 1) r) (hp : Formalism.FourierDecayAlt.D.IsLocPt (γ.1.map Prod.swap) (r + 1))
    (F : ThB.Mx (k0 + 1) r → (L.Wq →L[ℂ] L.Wp)),
    L.c = cStd → Ds.z = L.z → Ds.z' = L.z' → Ds.π = L.π → Ds.π' = L.π' → Ds.μW = L.μW → Ds.μN = L.μN →
    Ds.μW' = L.μW' → IsKFinCoefH L.σ F → Formalism.FourierDecayAlt.B.InCC (A0 (k0 + 1) r) 1 F →
    0 < ThB.Gpt (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') γ →
    g ∈ Formalism.FourierDecayAlt.B.GV (k0 + 1) r → Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.D.ptMatN (γ.1.map Prod.swap) (r + 1) →
    ∃ θ, Formalism.FourierDecayAlt.D.IsNormCut Ds g (Formalism.FourierDecayAlt.D.muR Ds g (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm (γ.1.map Prod.swap))) θ ∧
      Integrable (fun q => θ q • Formalism.FourierDecayAlt.D.orbIntegrand Ds g F q) Ds.μSS
def RepIndep : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq)
    (F : ThB.Mx (k0 + 1) r → (L.Wq →L[ℂ] L.Wp)) (γ : Point ℂ (r + 1)),
    L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ → Ds.z = L.z → Ds.z' = L.z' → Ds.π = L.π → Ds.π' = L.π' → Ds.μW = L.μW →
    Ds.μN = L.μN → Ds.μW' = L.μW' → IsKFinCoefH L.σ F →
    Formalism.FourierDecayAlt.B.InCC (A0 (k0 + 1) r) 1 F →
    0 < ThB.Gpt (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') γ →
    ∀ (g₁ : ThB.Mx (k0 + 1) r) (μ₁ : Measure (Mt (k0 + 1) r)) (ν₁ : Measure (PairSp (k0 + 1) r))
      (g₂ : ThB.Mx (k0 + 1) r) (μ₂ : Measure (Mt (k0 + 1) r)) (ν₂ : Measure (PairSp (k0 + 1) r)),
      (IsPtRep L γ g₁ ∧ IsRelStab L g₁ ∧ IsRootMeas L γ g₁ μ₁ ∧ IsOrbQuot L g₁ μ₁ ν₁) →
      (IsPtRep L γ g₂ ∧ IsRelStab L g₂ ∧ IsRootMeas L γ g₂ μ₂ ∧ IsOrbQuot L g₂ μ₂ ν₂) →
      hsNormSq (OrbInt L F g₁ ν₁) = hsNormSq (OrbInt L F g₂ ν₂)
def bD : List (ℕ × ℂ) → ℕ → ℕ
  | [], _ => 0
  | (s, _) :: rest, p => if p < s then 0 else 1 + bD rest (p - s)
def GoodL (l : List (ℕ × ℂ)) : Prop := ∀ b ∈ l, 1 ≤ b.1 ∧ b.2 ≠ 0
theorem goodL_tail {x : ℕ × ℂ} {l : List (ℕ × ℂ)} (h : GoodL (x :: l)) : GoodL l :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)
theorem partner_partner (l : List (ℕ × ℂ)) (a : ℕ) (ha : a < Formalism.FourierDecayAlt.D.ptSize l) :
    Formalism.FourierDecayAlt.D.ptPartner l (Formalism.FourierDecayAlt.D.ptPartner l a) = a := by
  induction l generalizing a with
  | nil => simp [Formalism.FourierDecayAlt.D.ptSize] at ha
  | cons x l ih =>
    obtain ⟨s, t⟩ := x
    simp only [Formalism.FourierDecayAlt.D.ptSize, List.map_cons, List.sum_cons] at ha
    simp only [Formalism.FourierDecayAlt.D.ptPartner]
    by_cases h : a < s
    · simp only [if_pos h]
      rw [if_pos (show s - 1 - a < s by omega)]
      omega
    · simp only [if_neg h]
      rw [if_neg (show ¬ (s + Formalism.FourierDecayAlt.D.ptPartner l (a - s) < s) by omega), Nat.add_sub_cancel_left,
        ih (a - s) (by simp only [Formalism.FourierDecayAlt.D.ptSize]; omega)]
      omega
theorem partner_order (l : List (ℕ × ℂ)) (hl : GoodL l) (a b : ℕ) (hab : a < b)
    (hb : b < Formalism.FourierDecayAlt.D.ptSize l) :
    (bD l a = bD l b ↔ Formalism.FourierDecayAlt.D.ptPartner l b < Formalism.FourierDecayAlt.D.ptPartner l a) := by
  induction l generalizing a b with
  | nil => simp [Formalism.FourierDecayAlt.D.ptSize] at hb
  | cons x l ih =>
    obtain ⟨s, t⟩ := x
    have hs := (hl (s, t) (List.mem_cons_self)).1
    simp only [Formalism.FourierDecayAlt.D.ptSize, List.map_cons, List.sum_cons] at hb
    simp only [bD, Formalism.FourierDecayAlt.D.ptPartner]
    by_cases hbs : b < s
    · have has : a < s := by omega
      simp only [if_pos hbs, if_pos has]
      constructor
      · intro _; omega
      · intro _; trivial
    · by_cases has : a < s
      · simp only [if_pos has, if_neg hbs]
        constructor
        · intro h; omega
        · intro h; omega
      · simp only [if_neg has, if_neg hbs]
        have := ih (goodL_tail hl) (a - s) (b - s) (by omega) (by simp only [Formalism.FourierDecayAlt.D.ptSize]; omega)
        constructor
        · intro h
          have h' : bD l (a - s) = bD l (b - s) := by omega
          have := this.1 h'
          omega
        · intro h
          have h' : Formalism.FourierDecayAlt.D.ptPartner l (b - s) < Formalism.FourierDecayAlt.D.ptPartner l (a - s) := by omega
          have := this.2 h'
          omega
theorem blockIdx_bD (l : List (ℂ × ℕ)) (p : ℕ) : blockIdx l p = bD (l.map Prod.swap) p := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨t, s⟩ := x
    simp only [blockIdx, bD, List.map_cons, Prod.swap_prod_mk, ih]
theorem cast_perm_val {n m : ℕ} (h : n = m) (e : Equiv.Perm (Fin n)) (x : Fin m) :
    ((h ▸ e) x).val = (e ⟨x.val, h ▸ x.isLt⟩).val := by
  subst h
  rfl
theorem goodL_swap {r : ℕ} (γ : Point ℂ (r + 1)) : GoodL (γ.1.map Prod.swap) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
  exact ⟨(γ.2.1 x hx).2, (γ.2.1 x hx).1⟩
def wPt {r : ℕ} (γ : Point ℂ (r + 1)) : Equiv.Perm (Fin (r + 1)) :=
  (isLocPt_swap γ).2 ▸ Formalism.FourierDecayAlt.D.ptPerm (γ.1.map Prod.swap)
def dPt {r : ℕ} (γ : Point ℂ (r + 1)) : Fin (r + 1) → ℂ := fun a => Formalism.FourierDecayAlt.D.ptScal (γ.1.map Prod.swap) a.val
theorem wPt_val {r : ℕ} (γ : Point ℂ (r + 1)) (x : Fin (r + 1)) :
    (wPt γ x).val = Formalism.FourierDecayAlt.D.ptPartner (γ.1.map Prod.swap) x.val := by
  unfold wPt
  rw [cast_perm_val]
  exact (Formalism.FourierDecayAlt.P.ptPerm_spec _ (r + 1) (isLocPt_swap γ)).1 _
theorem wPt_invol {r : ℕ} (γ : Point ℂ (r + 1)) (x : Fin (r + 1)) : wPt γ (wPt γ x) = x := by
  apply Fin.ext
  rw [wPt_val, wPt_val]
  exact partner_partner _ _ (by rw [(isLocPt_swap γ).2]; exact x.isLt)
theorem wPt_symm {r : ℕ} (γ : Point ℂ (r + 1)) (x : Fin (r + 1)) : (wPt γ).symm x = wPt γ x :=
  (wPt γ).symm_apply_eq.mpr (wPt_invol γ x).symm
theorem root_iff {r : ℕ} (γ : Point ℂ (r + 1)) (a b : Fin (r + 1)) (hab : a < b) :
    blockIdx γ.1 a.val = blockIdx γ.1 b.val ↔ (wPt γ).symm b < (wPt γ).symm a := by
  rw [blockIdx_bD, blockIdx_bD, wPt_symm, wPt_symm, Fin.lt_def, wPt_val, wPt_val]
  exact partner_order _ (goodL_swap γ) a.val b.val hab (by rw [(isLocPt_swap γ).2]; exact b.isLt)
def eRoot {r : ℕ} (γ : Point ℂ (r + 1)) : (rootPat γ) ≃ Formalism.FourierDecayAlt.C2.Lstidx (wPt γ) where
  toFun p := ⟨(p.1.2, p.1.1), by
    have hp := p.2
    simp only [rootPat, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨hp.1, (root_iff γ _ _ hp.1).1 hp.2⟩⟩
  invFun q := ⟨(q.1.2, q.1.1), by
    simp only [rootPat, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨q.2.1, (root_iff γ _ _ q.2.1).2 q.2.2⟩⟩
  left_inv p := by rfl
  right_inv q := by rfl
def Tmap {r : ℕ} (γ : Point ℂ (r + 1)) (x : Formalism.FourierDecayAlt.C2.Lstidx (wPt γ) → ℂ) : (rootPat γ) → ℂ :=
  fun p => (starRingEnd ℂ) (x (eRoot γ p))
def Tinv {r : ℕ} (γ : Point ℂ (r + 1)) (y : (rootPat γ) → ℂ) : Formalism.FourierDecayAlt.C2.Lstidx (wPt γ) → ℂ :=
  fun q => (starRingEnd ℂ) (y ((eRoot γ).symm q))
section root
variable {k0 r : ℕ} (L : LocBessel (k0 + 1) r) {Wp' Wq' : Type} [NormedAddCommGroup Wp'] [InnerProductSpace ℂ Wp']
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r Wp' Wq')
  (hz : Ds.z = L.z) (γ : Point ℂ (r + 1)) {g : Formalism.FourierDecayAlt.B.Mat (k0 + 1) r} (hg : g ∈ Formalism.FourierDecayAlt.B.GV (k0 + 1) r)
  (hZ : Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.C2.monoP (wPt γ) (dPt γ))
include hz hg hZ
end root
def OrbJNormIndep : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq)
    (F : Formalism.FourierDecayAlt.B.Mat k r → (Wq →L[ℂ] Wp)) (p : Formalism.FourierDecayAlt.C.LPt) (hp : Formalism.FourierDecayAlt.D.IsLocPt p (r + 1))
    (g₁ g₂ : Formalism.FourierDecayAlt.B.Mat k r), g₁ ∈ Formalism.FourierDecayAlt.B.GV k r → g₂ ∈ Formalism.FourierDecayAlt.B.GV k r →
    Zhat k r D.z D.z' g₁ = Formalism.FourierDecayAlt.D.ptMatN p (r + 1) → Zhat k r D.z D.z' g₂ = Formalism.FourierDecayAlt.D.ptMatN p (r + 1) →
    0 < Formalism.FourierDecayAlt.D.ptG (Tz k r D.z * Tz k r D.z') r p →
    (∃ θ, Formalism.FourierDecayAlt.D.IsNormCut D g₁ (Formalism.FourierDecayAlt.D.muR D g₁ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) θ ∧
      Integrable (fun q => θ q • Formalism.FourierDecayAlt.D.orbIntegrand D g₁ F q) D.μSS) →
    (∃ θ, Formalism.FourierDecayAlt.D.IsNormCut D g₂ (Formalism.FourierDecayAlt.D.muR D g₂ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) θ ∧
      Integrable (fun q => θ q • Formalism.FourierDecayAlt.D.orbIntegrand D g₂ F q) D.μSS) →
    (Formalism.FourierDecayAlt.B.hsInner (Formalism.FourierDecayAlt.D.orbJ D g₁ (Formalism.FourierDecayAlt.D.muR D g₁ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F)
      (Formalism.FourierDecayAlt.D.orbJ D g₁ (Formalism.FourierDecayAlt.D.muR D g₁ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F)).re =
    (Formalism.FourierDecayAlt.B.hsInner (Formalism.FourierDecayAlt.D.orbJ D g₂ (Formalism.FourierDecayAlt.D.muR D g₂ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F)
      (Formalism.FourierDecayAlt.D.orbJ D g₂ (Formalism.FourierDecayAlt.D.muR D g₂ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F)).re
section HSinv
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
end HSinv
def chi0 (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)
def chiE (Lt : Lev) (E : List ℕ) (δ : ℝ) (g : Mat Lt.k0 Lt.r) : ℝ :=
  (E.map fun l => if hl : l < Lt.r + 2 then
    chi0 (Complex.normSq (Dmin (Lt.k0 + 1) Lt.r Lt.z Lt.z' g ⟨l, hl⟩) / δ) else 1).prod
open Classical in

def cellF (Lt : Lev) (E : List ℕ) {N : ℕ}
    (ws : Fin N → List (Fin (2 * Lt.r + (Lt.k0 + 1) + 1) × Fin (2 * Lt.r + (Lt.k0 + 1) + 1)))
    (a : Fin N → Mat Lt.k0 Lt.r → (Lt.Hom →L[ℂ] Lt.Hom)) (δ : ℝ) (F : Lt.GF) : Lt.GF := fun g =>
  if g ∈ UH (Hpk (Lt.k0 + 1) Lt.r) ∧ g ∈ OnePlaceEstimates.minorsNe Lt E ∧ 0 < Gf (Lt.k0 + 1) Lt.r Lt.z Lt.z' g then
    ∑ n, a n g (Lt.Eword (ws n) (fun y => ((chiE Lt E δ y : ℝ) : ℂ) • F y) g)
  else 0
open scoped ContDiff in

def CellBudget : Prop :=
  ∀ (Lt : Lev) (E : List ℕ) (o : ℕ) (dP : ℝ) (N : ℕ)
    (ws : Fin N → List (Fin (2 * Lt.r + (Lt.k0 + 1) + 1) × Fin (2 * Lt.r + (Lt.k0 + 1) + 1)))
    (a : Fin N → Mat Lt.k0 Lt.r → (Lt.Hom →L[ℂ] Lt.Hom)),
    (∀ n, (ws n).length ≤ o) →
    (∀ n, ∃ U : Set (Mat Lt.k0 Lt.r), IsOpen U ∧
      UH (Hpk (Lt.k0 + 1) Lt.r) ∩ OnePlaceEstimates.minorsNe Lt E ∩ {g | 0 < Gf (Lt.k0 + 1) Lt.r Lt.z Lt.z' g} ⊆ U ∧
      ContDiffOn ℝ ∞ (a n) U) →
    (∀ n, ∀ w : List (Fin (2 * Lt.r + (Lt.k0 + 1) + 1) × Fin (2 * Lt.r + (Lt.k0 + 1) + 1)), ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ C : ℝ, ∀ g ∈ UH (Hpk (Lt.k0 + 1) Lt.r), ε ≤ Gf (Lt.k0 + 1) Lt.r Lt.z Lt.z' g →
        (∀ l ∈ E, ∀ hl : l < Lt.r + 2, δ ≤ Complex.normSq (Dmin (Lt.k0 + 1) Lt.r Lt.z Lt.z' g ⟨l, hl⟩)) →
        ‖Lt.EwordV w (a n) g‖ ≤ C * (1 + Lev.matNorm g) ^ (dP + 3 * ((Lt.r : ℝ) + 1) * w.length)) →
    ∀ (A : ℝ) (F : Lt.GF), (∀ mm : ℕ, IsCC (Lt.k0 + 1) Lt.r (A - 3 * ((Lt.r : ℝ) + 1) * mm) mm F) → ∀ ε : ℝ, 0 < ε → SuppGe Lt ε F →
    ∀ δ : ℝ, 0 < δ → ∀ mm : ℕ,
      IsCC (Lt.k0 + 1) Lt.r (A - dP - 3 * ((Lt.r : ℝ) + 1) * ((mm : ℝ) + o)) mm (cellF Lt E ws a δ F)
def cJ : ℝ := 12
section jc12
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
end jc12
open scoped ContDiff in

def CellVanish : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (μsec : GramWordSpace.Sec k0), L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ →
    IsSection (k0 + 1) r L.z L.z' μsec →
    ∀ (E : List ℕ) (o : ℕ) (dP : ℝ) (Θ : GramWordSpace.GFn L → GramWordSpace.GFn L) (N : ℕ)
      (ws : Fin N → List (Fin (2 * r + (k0 + 1) + 1) × Fin (2 * r + (k0 + 1) + 1)))
      (a : Fin N → Mat k0 r → ((L.Wq →L[ℂ] L.Wp) →L[ℂ] (L.Wq →L[ℂ] L.Wp))),
      GramWordSpace.IsInvC (GramWordSpace.levOf L μsec) (Finset.univ.sup fun n => (ws n).length) Θ → (∀ n, (ws n).length ≤ o) →
      (∀ n, ∃ U : Set (Mat k0 r), IsOpen U ∧
        UH (Hpk (k0 + 1) r) ∩ OnePlaceEstimates.minorsNe (GramWordSpace.levOf L μsec) E ∩ {g | 0 < Gf (k0 + 1) r L.z L.z' g} ⊆ U ∧
        ContDiffOn ℝ ∞ (a n) U) →
      (∀ F : GramWordSpace.GFn L, ∀ g ∈ UH (Hpk (k0 + 1) r),
        g ∈ OnePlaceEstimates.minorsNe (GramWordSpace.levOf L μsec) E → 0 < Gf (k0 + 1) r L.z L.z' g →
        GramWordSpace.CkAt (GramWordSpace.levOf L μsec) (Finset.univ.sup fun n => (ws n).length) F g →
        Θ F g = ∑ n, a n g ((GramWordSpace.levOf L μsec).Eword (ws n) F g)) →
      GramWordSpace.RadZeroC (GramWordSpace.levOf L μsec) o Θ →
      ∀ (A : ℝ) (F : GramWordSpace.GFn L), (∀ mm : ℕ, IsCC (k0 + 1) r (A - 3 * ((r : ℝ) + 1) * mm) mm F) → ∀ ε : ℝ, 0 < ε →
        SuppGe (GramWordSpace.levOf L μsec) ε F →
        cJ * ((r : ℝ) + 1) ^ 2 * ((o : ℝ) + (r : ℝ) * ((2 * r + (k0 + 1) + 1 : ℕ) : ℝ) + 1) +
          5 * ((r : ℝ) + 1) * ((o : ℝ) + 1) ≤ A →
        ∀ δ : ℝ, 0 < δ →
        ∀ q : (Fin r → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) → Tz (k0 + 1) r L.z * Tz (k0 + 1) r L.z' < Complex.normSq q.2 →
          L.J (cellF (GramWordSpace.levOf L μsec) E ws a δ F) (bigCell (k0 + 1) r q.1 (μsec q.2)) = 0
def deltaPt {r : ℕ} (γ : Point ℂ (r + 1)) : ℝ :=
  (1 / 2) * ((OnePlaceEstimates.endsC 0 γ.1).map fun e => if h : e ≤ r + 1 then
    min 1 (Complex.normSq ((ptMat γ).submatrix (Fin.castLE h) (Fin.castLE h)).det) else 1).prod
def CellReplT : Prop :=
  ∀ (D : D7) (k0 : ℕ), k0 + 1 = D.R.k → ∀ (L : LocBessel (k0 + 1) D.R.rS) (μsec : GramWordSpace.Sec k0),
    L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ → IsSection (k0 + 1) D.R.rS L.z L.z' μsec →
    ∀ (γ : Point ℂ (D.R.rS + 1)) (o : ℕ) (dP : ℝ) (Θ : GramWordSpace.GFn L → GramWordSpace.GFn L),
      OnePlaceEstimates.IsCellOpAt (GramWordSpace.levOf L μsec) (OnePlaceEstimates.endsC 0 γ.1) o dP Θ → GramWordSpace.RadZeroC (GramWordSpace.levOf L μsec) o Θ →
      ∀ A : ℝ, cJ * ((D.R.rS : ℝ) + 1) ^ 2 * ((o : ℝ) + (D.R.rS : ℝ) * D.R.r + 1) +
        5 * ((D.R.rS : ℝ) + 1) * ((o : ℝ) + 1) ≤ A → ∀ F : GramWordSpace.GFn L, (∀ mm : ℕ, IsCC (k0 + 1) D.R.rS (A - 3 * ((D.R.rS : ℝ) + 1) * mm) mm F) → ∀ ε : ℝ, 0 < ε →
        SuppGe (GramWordSpace.levOf L μsec) ε F →
        ∃ F' : GramWordSpace.GFn L,
          (∀ mm : ℕ, IsCC (k0 + 1) D.R.rS (A - dP - 3 * ((D.R.rS : ℝ) + 1) * ((mm : ℝ) + o)) mm F') ∧
          SuppGe (GramWordSpace.levOf L μsec) ε F' ∧
          (∀ q : (Fin D.R.rS → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) →
            Tz (k0 + 1) D.R.rS L.z * Tz (k0 + 1) D.R.rS L.z' < Complex.normSq q.2 →
            L.J F' (bigCell (k0 + 1) D.R.rS q.1 (μsec q.2)) = 0) ∧
          ∀ (g : Matrix (Fin (2 * D.R.rS + (k0 + 1) + 1)) (Fin (2 * D.R.rS + (k0 + 1) + 1)) ℂ)
            (μR : Measure (Mt (k0 + 1) D.R.rS)) (ν : Measure (PairSp (k0 + 1) D.R.rS)),
            0 < ThB.Gpt (Tz (k0 + 1) D.R.rS L.z) (Tz (k0 + 1) D.R.rS L.z') γ →
            IsPtRep L γ g → IsRelStab L g → IsRootMeas L γ g μR → IsOrbQuot L g μR ν →
              OrbInt L (Θ F) g ν = OrbInt L F' g ν
section HSadj
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def hsE : (Wq →L[ℂ] Wp) ≃ₗ[ℂ] PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp) where
  toFun A := WithLp.toLp 2 fun i => A (stdOrthonormalBasis ℂ Wq i)
  invFun v := LinearMap.toContinuousLinearMap ((stdOrthonormalBasis ℂ Wq).toBasis.constr ℂ (fun i => (WithLp.ofLp v) i))
  map_add' A B := by ext i; simp
  map_smul' c A := by ext i; simp
  left_inv A := by
    apply ContinuousLinearMap.coe_injective
    refine (stdOrthonormalBasis ℂ Wq).toBasis.ext fun i => ?_
    simp
  right_inv v := by
    ext i
    simp
theorem hsInner_hsE (A B : Wq →L[ℂ] Wp) : Formalism.FourierDecayAlt.B.hsInner A B = ⟪hsE B, hsE A⟫_ℂ := rfl
def adjHS (T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  LinearMap.toContinuousLinearMap ((hsE.symm.toLinearMap) ∘ₗ
    (LinearMap.adjoint (hsE.toLinearMap ∘ₗ T.toLinearMap ∘ₗ hsE.symm.toLinearMap)) ∘ₗ hsE.toLinearMap)
theorem adjHS_spec (T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) (A B : Wq →L[ℂ] Wp) :
    Formalism.FourierDecayAlt.B.hsInner (T A) B = Formalism.FourierDecayAlt.B.hsInner A (adjHS T B) := by
  rw [hsInner_hsE, hsInner_hsE]
  have e1 : hsE (T A) = (hsE.toLinearMap ∘ₗ T.toLinearMap ∘ₗ hsE.symm.toLinearMap) (hsE A) := by simp
  have e2 : hsE (adjHS T B) = LinearMap.adjoint (hsE.toLinearMap ∘ₗ T.toLinearMap ∘ₗ hsE.symm.toLinearMap) (hsE B) := by
    simp [adjHS]
  rw [e1, e2, LinearMap.adjoint_inner_left]
end HSadj
section HSadj2
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
theorem adjHS_add (T₁ T₂ : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) : adjHS (T₁ + T₂) = adjHS T₁ + adjHS T₂ := by
  apply ContinuousLinearMap.coe_injective
  simp [adjHS, LinearMap.comp_add, LinearMap.add_comp, map_add]
theorem adjHS_smul (c : ℂ) (T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) : adjHS (c • T) = (starRingEnd ℂ c) • adjHS T := by
  apply ContinuousLinearMap.coe_injective
  have e : (hsE.toLinearMap ∘ₗ (c • T).toLinearMap ∘ₗ hsE.symm.toLinearMap : PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp) →ₗ[ℂ] _) =
      c • (hsE.toLinearMap ∘ₗ T.toLinearMap ∘ₗ hsE.symm.toLinearMap) := by
    ext v
    simp
  simp only [adjHS, LinearMap.coe_toContinuousLinearMap']
  rw [e, LinearMap.adjoint.map_smulₛₗ]
  ext x
  simp
def adjHSR : ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) →ₗ[ℝ] ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) where
  toFun := adjHS
  map_add' := adjHS_add
  map_smul' c T := by
    have h1 : c • T = ((c : ℂ)) • T := (Complex.coe_smul c T).symm
    have h2 : c • adjHS T = ((c : ℂ)) • adjHS T := (Complex.coe_smul c (adjHS T)).symm
    simp only [RingHom.id_apply]
    rw [h1, h2, adjHS_smul, Complex.conj_ofReal]
end HSadj2
section cellOp
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def cellTerms (w : List (Formalism.MainNotions.BridgeLemma₃.cal_Ix k r)) (a : Formalism.FourierDecayAlt.B.Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))) :
    List (Formalism.FourierDecayAlt.B.DTerm k r Wp Wq) :=
  (Formalism.MainNotions.BridgeLemma₃.cal_expE w).attach.map fun cv =>
    { coef := fun g => cv.1.1 • a g
      coefAdj := fun g => adjHS (cv.1.1 • a g)
      word := cv.1.2
      word_lie := fun X hX => Formalism.MainNotions.BridgeLemma₃.cal_expE_lie w cv.1 cv.2 X hX
      adj_id := by
        intro x A B
        exact adjHS_spec (cv.1.1 • a x) A B }
def cellOp {N : ℕ} (ws : Fin N → List (Formalism.MainNotions.BridgeLemma₃.cal_Ix k r))
    (a : Fin N → Formalism.FourierDecayAlt.B.Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))) : Formalism.FourierDecayAlt.B.DiffOp k r Wp Wq :=
  (List.finRange N).flatMap fun n => cellTerms (ws n) (a n)
end cellOp
section cellOp2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end cellOp2
section cellOp3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end cellOp3
def CkAtE (Lt : Lev) (o : ℕ) (F : Lt.GF) (g₀ : Mat Lt.k0 Lt.r) : Prop :=
  ∃ (U : Set (Mat Lt.k0 Lt.r)) (F' : Lt.GF), IsOpen U ∧ g₀ ∈ U ∧ ContDiffOn ℝ o F' U ∧
    ∀ g ∈ U, g ∈ UH (Hpk (Lt.k0 + 1) Lt.r) → F g = F' g
section zeroOp
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def zeroOp (o : ℕ) : Formalism.FourierDecayAlt.B.DiffOp k r Wp Wq :=
  [{ coef := fun _ => 0
     coefAdj := fun _ => 0
     word := List.replicate o 0
     word_lie := fun X hX => by
       rw [List.eq_of_mem_replicate hX]
       simp [Formalism.FourierDecayAlt.B.inLie]
     adj_id := fun x A B => by simp [hsInner_hsE] }]
end zeroOp
def bigPosE (Lt : Lev) : Set (Mat Lt.k0 Lt.r) :=
  {g | g ∈ UH (Hpk (Lt.k0 + 1) Lt.r) ∧ (∀ l : Fin (Lt.r + 2), Dmin (Lt.k0 + 1) Lt.r Lt.z Lt.z' g l ≠ 0) ∧
    0 < Gf (Lt.k0 + 1) Lt.r Lt.z Lt.z' g}
open scoped ContDiff in

def CellVanishE : Prop :=
  ∀ (k0 r : ℕ) (L : LocBessel (k0 + 1) r) (μsec : GramWordSpace.Sec k0), L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ →
    IsSection (k0 + 1) r L.z L.z' μsec →
    ∀ (E : List ℕ) (o : ℕ) (Θ : GramWordSpace.GFn L → GramWordSpace.GFn L) (N : ℕ)
      (ws : Fin N → List (Fin (2 * r + (k0 + 1) + 1) × Fin (2 * r + (k0 + 1) + 1)))
      (a : Fin N → Mat k0 r → ((L.Wq →L[ℂ] L.Wp) →L[ℂ] (L.Wq →L[ℂ] L.Wp))),
      (∀ h ∈ UWset (k0 + 1) r L.z, ∀ n ∈ Nset (k0 + 1) r, ∀ h' ∈ UWset (k0 + 1) r L.z', ∀ n' ∈ Nset (k0 + 1) r,
        ∀ F : GramWordSpace.GFn L,
        (∀ g ∈ UH (Hpk (k0 + 1) r), CkAtE (GramWordSpace.levOf L μsec) (Finset.univ.sup fun n => (ws n).length) F g) →
        ∀ g ∈ UH (Hpk (k0 + 1) r), Θ ((GramWordSpace.levOf L μsec).act h n h' n' F) g =
          (GramWordSpace.levOf L μsec).act h n h' n' (Θ F) g) →
      (∀ n, (ws n).length ≤ o) →
      (∀ n, ∃ U : Set (Mat k0 r), IsOpen U ∧
        UH (Hpk (k0 + 1) r) ∩ OnePlaceEstimates.minorsNe (GramWordSpace.levOf L μsec) E ∩ {g | 0 < Gf (k0 + 1) r L.z L.z' g} ⊆ U ∧
        ContDiffOn ℝ ∞ (a n) U) →
      (∀ F : GramWordSpace.GFn L, ∀ g ∈ UH (Hpk (k0 + 1) r),
        g ∈ OnePlaceEstimates.minorsNe (GramWordSpace.levOf L μsec) E → 0 < Gf (k0 + 1) r L.z L.z' g →
        CkAtE (GramWordSpace.levOf L μsec) (Finset.univ.sup fun n => (ws n).length) F g →
        Θ F g = ∑ n, a n g ((GramWordSpace.levOf L μsec).Eword (ws n) F g)) →
      (∀ J : GramWordSpace.GFn L, (∀ g ∈ bigPosE (GramWordSpace.levOf L μsec), CkAtE (GramWordSpace.levOf L μsec) o J g) →
        (∀ h ∈ UWset (k0 + 1) r L.z, ∀ n ∈ Nset (k0 + 1) r, ∀ h' ∈ UWset (k0 + 1) r L.z', ∀ n' ∈ Nset (k0 + 1) r,
          ∀ g ∈ bigPosE (GramWordSpace.levOf L μsec), (GramWordSpace.levOf L μsec).act h n h' n' J g = J g) →
        ∀ g ∈ bigPosE (GramWordSpace.levOf L μsec), Θ J g = 0) →
      ∀ (A : ℝ) (F : GramWordSpace.GFn L), (∀ mm : ℕ, IsCC (k0 + 1) r (A - 3 * ((r : ℝ) + 1) * mm) mm F) → ∀ ε : ℝ, 0 < ε →
        SuppGe (GramWordSpace.levOf L μsec) ε F →
        cJ * ((r : ℝ) + 1) ^ 2 * ((o : ℝ) + (r : ℝ) * ((2 * r + (k0 + 1) + 1 : ℕ) : ℝ) + 1) +
          5 * ((r : ℝ) + 1) * ((o : ℝ) + 1) ≤ A →
        ∀ δ : ℝ, 0 < δ →
        ∀ q : (Fin r → ℂ) × ℂ, (∀ i, q.1 i ≠ 0) → Tz (k0 + 1) r L.z * Tz (k0 + 1) r L.z' < Complex.normSq q.2 →
          L.J (cellF (GramWordSpace.levOf L μsec) E ws a δ F) (bigCell (k0 + 1) r q.1 (μsec q.2)) = 0
end Formalism.MainNotions.BigCellDensity


