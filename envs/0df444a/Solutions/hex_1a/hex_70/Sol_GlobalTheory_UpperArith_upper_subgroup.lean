-- Prove2me | solution 1 for GlobalTheory.UpperArith.upper_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:18:13.638619+00:00
-- url     : https://prove2.me/submissions/e9b8aa7b-d3a6-4465-858a-f09b794712f1

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_38.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUpperArithmeticGroupUnipotentUnitary
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.UpperArith
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U] [MulAction U C]

theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U]
    [MulAction U C] (M : TwoLevels E r U C) (c : C) (g : ℕ) (hU : M.UnipotentOver g) :
    ∃ Γo : Subgroup (GL (Fin r) E), (∀ γ ∈ Γo, IsUStab (M.comp c).Gm (M.comp c).L' γ) ∧
      (∀ γ ∈ Γo, GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsUnipotentModOver (M.comp c).L' g γ) ∧
      ∀ u : U, u • c = c → M.tr u c ∈ Γo := by
  classical
  have hup : ∀ β : GL (Fin r) E, β ∈ M.upper c ↔
      ∃ u : U, u • c = c ∧ ∃ γ ∈ (M.comp c).Γ, β = γ * M.tr u c := fun β => Iff.rfl
  have hconj : ∀ u : U, u • c = c → ∀ γ : GL (Fin r) E,
      γ ∈ (M.comp c).Γ ↔ M.tr u c * γ * (M.tr u c)⁻¹ ∈ (M.comp c).Γ := by
    intro u hu γ
    have h := M.tr_conj u c γ
    rw [hu] at h
    exact h
  have hmul : ∀ u v : U, u • c = c → v • c = c →
      M.tr (u * v) c * (M.tr u c * M.tr v c)⁻¹ ∈ (M.comp c).Γ := by
    intro u v hu hv
    have h := M.tr_mul u v c
    have huv : (u * v) • c = c := by rw [SemigroupAction.mul_smul, hv, hu]
    rw [hv, huv] at h
    exact h
  have h1 : M.tr 1 c ∈ (M.comp c).Γ := by
    have h := hmul 1 1 (_root_.one_smul U c) (_root_.one_smul U c)
    have e : M.tr (1 * 1) c * (M.tr 1 c * M.tr 1 c)⁻¹ = (M.tr 1 c)⁻¹ := by
      rw [_root_.mul_one]
      group
    rw [e] at h
    have h' := (M.comp c).Γ.inv_mem h
    rwa [_root_.inv_inv] at h'
  let Γo : Subgroup (GL (Fin r) E) :=
    { carrier := M.upper c
      mul_mem' := by
        intro a b ha hb
        obtain ⟨u, hu, γ1, hγ1, rfl⟩ := (hup a).mp ha
        obtain ⟨v, hv, γ2, hγ2, rfl⟩ := (hup b).mp hb
        refine (hup _).mpr ⟨u * v, by rw [SemigroupAction.mul_smul, hv, hu],
          γ1 * (M.tr u c * γ2 * (M.tr u c)⁻¹) * (M.tr (u * v) c * (M.tr u c * M.tr v c)⁻¹)⁻¹, ?_, ?_⟩
        · exact (M.comp c).Γ.mul_mem ((M.comp c).Γ.mul_mem hγ1 ((hconj u hu γ2).mp hγ2))
            ((M.comp c).Γ.inv_mem (hmul u v hu hv))
        · group
      one_mem' := (hup 1).mpr ⟨1, _root_.one_smul U c, (M.tr 1 c)⁻¹, (M.comp c).Γ.inv_mem h1, by group⟩
      inv_mem' := by
        intro a ha
        obtain ⟨u, hu, γ, hγ, rfl⟩ := (hup a).mp ha
        have hu' : u⁻¹ • c = c := by rw [_root_.inv_smul_eq_iff, hu]
        have hδ : M.tr 1 c * (M.tr u⁻¹ c * M.tr u c)⁻¹ ∈ (M.comp c).Γ := by
          have h := hmul u⁻¹ u hu' hu
          rwa [_root_.inv_mul_cancel] at h
        refine (hup _).mpr ⟨u⁻¹, hu', (M.tr u c)⁻¹ * γ⁻¹ * M.tr u c * (M.tr 1 c)⁻¹ *
          (M.tr 1 c * (M.tr u⁻¹ c * M.tr u c)⁻¹), ?_, ?_⟩
        · refine (M.comp c).Γ.mul_mem ((M.comp c).Γ.mul_mem ?_ ((M.comp c).Γ.inv_mem h1)) hδ
          rw [hconj u hu]
          have e : M.tr u c * ((M.tr u c)⁻¹ * γ⁻¹ * M.tr u c) * (M.tr u c)⁻¹ = γ⁻¹ := by group
          rw [e]
          exact (M.comp c).Γ.inv_mem hγ
        · group }
  refine ⟨Γo, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨u, hu, γ, hγ, rfl⟩ := (hup β).mp hβ
    have hst := (M.comp c).Γ_stab γ hγ
    constructor
    · intro x y
      rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hst.1,
        M.comp_Gm c]
      exact M.tr_herm u c x y
    · intro x
      rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      have h2 := M.tr_L' u c x
      rw [hu] at h2
      rw [h2]
      exact M.Γ_L' c γ hγ _
  · intro β hβ P hP
    have hP' : P.IsPrime ∧ P.LiesOver (Ideal.span {((g : ℕ) : ℤ)}) := hP
    refine ⟨r, fun v hv => ?_⟩
    have hov := hP'.2.over
    have h3 : ((g : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [← hov]
      exact Ideal.mem_span_singleton_self _
    have h4 : algebraMap ℤ (𝓞 E) ((g : ℕ) : ℤ) ∈ P := h3
    rw [_root_.map_natCast] at h4
    exact hU c β hβ P hP'.1 h4 v hv
  · intro u hu
    exact (hup _).mpr ⟨u, hu, 1, (M.comp c).Γ.one_mem, (_root_.one_mul _).symm⟩
