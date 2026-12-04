-- Prove2me | solution 1 for GlobalTheory.ToricRank.le_finrank_eigenSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:50.057386+00:00
-- url     : https://prove2.me/submissions/78c18dc0-7915-4445-8cb5-3cb85689ce38

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Theorems.hex_07.hex_e7.Thm_GlobalTheory_ToricRank_exists_solutions
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5e.hex_e5.Thm_GlobalTheory_ConstLie_Tr_smul
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ToricRank
open Matrix GlobalTheory.EigenSplit
namespace GlobalTheory.ToricRank
theorem _root_.solution {R V F O X : Type} [CommRing R] [CommRing V] [IsDomain V] [Field F] [Algebra R V]
    [Algebra V F] [IsFractionRing V F] [CommRing O] [Module.Finite ℤ O] [AddCommGroup X] [Module O X] (π : R)
    (hπ : ¬ IsUnit (algebraMap R V π)) (hd : ∀ c : V, c ≠ 0 → ∃ n, c ∣ algebraMap R V π ^ n) (τ : O →+* V)
    {g r s : ℕ} (M : O → Matrix (Fin g) (Fin g) R) (ρ : O →+* Module.End F (Fin g → F))
    (hM : ∀ a w, ρ a w = w ᵥ* (M a).map ((algebraMap V F).comp (algebraMap R V))) (σ : O → O)
    (b : Module.Basis (Fin r) ℤ X) (φ : Fin s → (X →+ F)) (hφ : LinearIndependent F φ)
    (hφ' : ∀ k a x, φ k (σ a • x) = algebraMap V F (τ a) * φ k x)
    (hC : ∀ n, ∃ (C : Matrix (Fin r) (Fin g) R) (D : Matrix (Fin g) (Fin r) R), C * D = 1 ∧ ∀ a k j,
      π ^ (n + 1) ∣ (C * M a - (Matrix.of fun k j => (b.repr (σ a • b j) k : R)) * C) k j) :
    s ≤ Module.finrank F (eigenSub ρ ((algebraMap V F).comp τ)) := by
  classical
  have hinj := IsFractionRing.injective V F
  obtain ⟨d, hd'⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors V)
    (fun p : _ × _ => (φ p.1 (b p.2) : F))
  choose Φ₀ hΦ₀ using hd'
  let Φ : Matrix (Fin s) (Fin r) V := Matrix.of fun k j => Φ₀ (k, j)
  have hΦ : ∀ k j, algebraMap V F (Φ k j) = algebraMap V F d * φ k (b j) := fun k j =>
    (hΦ₀ (k, j)).trans (Algebra.smul_def _ _)
  clear_value Φ
  have hd0 : algebraMap V F d ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.coe_ne_zero d)
  obtain ⟨m, o, ho⟩ := Module.Finite.exists_fin (R := ℤ) (M := O)
  let B' : O → Matrix (Fin g) (Fin g) V := fun a => (M a).map (algebraMap R V) - τ a • 1
  let B : Matrix (Fin g) (Fin m × Fin g) V := Matrix.of fun i p => B' (o p.1) i p.2
  obtain ⟨W, N', hW, hN'⟩ := exists_solutions F (algebraMap R V π) hπ hd B Φ
    (fun u hu => by
      have h₁ : ∑ k, (algebraMap V F (u k) * algebraMap V F d) • φ k = 0 := by
        refine AddMonoidHom.toIntLinearMap_injective (b.ext fun j => ?_)
        have := congrArg (algebraMap V F) (congrFun hu j)
        simpa [vecMul, dotProduct, hΦ, mul_assoc] using this
      funext k
      have := Fintype.linearIndependent_iff.1 hφ _ h₁ k
      exact hinj ((mul_eq_zero.1 this).resolve_right hd0 |>.trans (map_zero _).symm))
    (fun n => by
      obtain ⟨C, D', hCD, hC⟩ := hC n
      have key : ∀ k p, algebraMap R V π ^ (n + 1) ∣ (Φ * C.map (algebraMap R V) * B) k p := fun k p => by
        have e₁ : Φ * (Matrix.of fun k j => (b.repr (σ (o p.1) • b j) k : R)).map (algebraMap R V) =
            τ (o p.1) • Φ := by
          ext k j
          refine hinj ?_
          have h₁ := hφ' k (o p.1) (b j)
          rw [← b.sum_repr (σ (o p.1) • b j), map_sum] at h₁
          simp only [Matrix.mul_apply, map_sum, map_mul, hΦ, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
            Matrix.of_apply, map_intCast, mul_assoc, ← Finset.mul_sum]
          rw [mul_left_comm]
          congr 1
          simpa [mul_comm] using h₁
        have e₂ : (Φ * C.map (algebraMap R V) * B) k p = (Φ * (C * M (o p.1) -
            (Matrix.of fun k j => (b.repr (σ (o p.1) • b j) k : R)) * C).map (algebraMap R V)) k p.2 := by
          change (Φ * C.map (algebraMap R V) * B' (o p.1)) k p.2 = _
          rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, Matrix.mul_sub,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        rw [e₂, Matrix.mul_apply]
        refine Finset.dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
        rw [← map_pow]
        exact map_dvd _ (hC (o p.1) i p.2)
      choose Z hZ using key
      exact ⟨C.map (algebraMap R V), D'.map (algebraMap R V), Matrix.of Z,
        by rw [← Matrix.map_mul, hCD, Matrix.map_one _ (map_zero _) (map_one _)], Matrix.ext hZ⟩)
  have mem : ∀ k, (W.map (algebraMap V F)) k ∈ eigenSub ρ ((algebraMap V F).comp τ) := fun k =>
    mem_eigenSub.2 fun a => by
    have ha : a ∈ Submodule.span ℤ (Set.range o) := ho ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l, rfl⟩ := ha
      have h₁ : W k ᵥ* B' (o l) = 0 := funext fun j => congrFun (congrFun hW k) (l, j)
      rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h₁
      rw [hM]
      funext j
      have h₂ := congrArg (algebraMap V F) (congrFun h₁ j)
      rw [RingHom.map_vecMul] at h₂
      exact h₂.trans (map_mul _ _ _)
    | zero => simp
    | add a a' _ _ h h' => rw [map_add, map_add, LinearMap.add_apply, h, h', add_smul]
    | smul z a _ h => rw [map_zsmul, map_zsmul, LinearMap.smul_apply, h, smul_assoc]
  have li : LinearIndependent F (W.map (algebraMap V F)).row := by
    rw [← Matrix.vecMul_injective_iff]
    have hu : IsUnit (W.map (algebraMap V F) * N'.map (algebraMap V F)) := by
      rw [← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      exact (map_ne_zero_iff _ hinj).2 hN'
    intro x y h
    refine Matrix.vecMul_injective_of_isUnit hu ?_
    dsimp only at h ⊢
    rw [← vecMul_vecMul, ← vecMul_vecMul, h]
  let w : Fin s → eigenSub ρ ((algebraMap V F).comp τ) := fun k => ⟨_, mem k⟩
  have li' : LinearIndependent F w := LinearIndependent.of_comp (Submodule.subtype _) li
  exact (Fintype.card_fin s).symm.trans_le li'.fintype_card_le_finrank
end GlobalTheory.ToricRank
