-- Prove2me | solution 1 for GlobalTheory.T.columns_group_fixes_adelic_lattice_iff_columns_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:15:33.880823+00:00
-- url     : https://prove2.me/submissions/cd2012db-a951-49f9-9ed5-692b98608ac0

import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLattice
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_b1.hex_26.Thm_GlobalTheory_St_G_Inter_hat_comap
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_St_G_MHat_embA_apply
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_St_G_MHat_fmat_embA
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_St_G_MHat_hA_incl_embA
import Theorems.hex_56.hex_28.Thm_GlobalTheory_St_G_MHat_hA_sum
import Theorems.hex_9c.hex_56.Thm_GlobalTheory_St_G_MHat_hform_cols
import Theorems.hex_7c.hex_53.Thm_GlobalTheory_St_G_MHat_symm_inclE
import Theorems.hex_fd.hex_53.Thm_GlobalTheory_St_G_MidLat_hconj
import Theorems.hex_42.hex_72.Thm_GlobalTheory_St_G_MidLat_latSpanS_le_span
import Theorems.hex_b4.hex_ad.Thm_GlobalTheory_St_G_MidLat_pair_prj
import Theorems.hex_a6.hex_0c.Thm_GlobalTheory_St_G_MidLat_prj_apply
import Theorems.hex_56.hex_0f.Thm_GlobalTheory_St_G_MidLat_prj_perp
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_St_G_MidLat_prj_spanE
import Theorems.hex_54.hex_24.Thm_GlobalTheory_St_G_MidLat_prj_spanF
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_St_G_Stabk_crd_mem_L
import Theorems.hex_be.hex_d0.Thm_GlobalTheory_St_G_Stabk_dual_iff
import Theorems.hex_49.hex_ac.Thm_GlobalTheory_St_G_Stabk_fix_comb
import Theorems.hex_5a.hex_69.Thm_GlobalTheory_St_G_Stabk_gen_step
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_St_G_Stabk_ic_add
import Theorems.hex_63.hex_f1.Thm_GlobalTheory_St_G_Stabk_ic_smul
import Theorems.hex_a8.hex_76.Thm_GlobalTheory_St_G_Stabk_inv_dq
import Theorems.hex_7c.hex_64.Thm_GlobalTheory_St_G_Stabk_inv_stab
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_St_G_Stabk_key0
import Theorems.hex_22.hex_81.Thm_GlobalTheory_St_G_Stabk_key1
import Theorems.hex_57.hex_8c.Thm_GlobalTheory_St_G_Stabk_mulVec_span
import Theorems.hex_c4.hex_63.Thm_GlobalTheory_St_G_Stabk_ratA_mem
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_St_G_Stabk_ratA_split
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_St_G_Stabk_smul_mem_subring
import Theorems.hex_98.hex_bc.Thm_GlobalTheory_St_G_Stabk_span_subring_ind
import Theorems.hex_ba.hex_92.Thm_GlobalTheory_St_G_mlat_Lb_le
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_St_G_mlat_T_ne
import Theorems.hex_a6.hex_a0.Thm_GlobalTheory_St_G_mlat_card
import Theorems.hex_ab.hex_02.Thm_GlobalTheory_St_G_mlat_hT_lc
import Theorems.hex_bc.hex_83.Thm_GlobalTheory_St_G_mlat_inj
import Theorems.hex_b0.hex_4a.Thm_GlobalTheory_St_G_mlat_lc_perp
import Theorems.hex_69.hex_dc.Thm_GlobalTheory_St_G_mlat_mem_dualL
import Theorems.hex_84.hex_b5.Thm_GlobalTheory_St_G_mlat_symm
import Theorems.hex_fa.hex_97.Thm_GlobalTheory_St_G_selfDual_lattice_hermitian_form_integral
import Theorems.hex_a0.hex_e3.Thm_GlobalTheory_St_crd_injective
import Theorems.hex_ab.hex_66.Thm_GlobalTheory_St_crd_sum_smul
import Theorems.hex_69.hex_da.Thm_GlobalTheory_St_gramR_mul_inv
import Theorems.hex_25.hex_14.Thm_GlobalTheory_St_gram_entry
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_St_hT_fe
import Theorems.hex_d7.hex_ef.Thm_GlobalTheory_St_hT_qFr_qFr
import Theorems.hex_ff.hex_ab.Thm_GlobalTheory_St_hT_qFr_rest
import Theorems.hex_12.hex_34.Thm_GlobalTheory_St_hT_symm_zero
import Theorems.hex_67.hex_94.Thm_GlobalTheory_St_hT_ze
import Theorems.hex_88.hex_ee.Thm_GlobalTheory_St_hT_zf
import Theorems.hex_20.hex_28.Thm_GlobalTheory_St_hT_zz_ne
import Theorems.hex_eb.hex_a6.Thm_GlobalTheory_St_hform_crd_setting
import Theorems.hex_23.hex_51.Thm_GlobalTheory_St_hspace_gram_det_ne
import Theorems.hex_3b.hex_3a.Thm_GlobalTheory_T_coordinateLattice_selfDual_isFullRank
import Theorems.hex_d9.hex_35.Thm_GlobalTheory_T_hermitian_dual_vector_norm_inv_not_mem_local
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_T_integralFiniteAdeleIso_commutes_with_conjugation
import Theorems.hex_47.hex_78.Thm_GlobalTheory_T_unitaryDatum_levelPrime_split_degree_gram_facts
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.S
section Params
open Formalism.BasicNotions
end Params
end Formalism.MainNotions.S
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St
variable {D : D7}
theorem qFrame_basis_gram : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∃ (Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E) (Qi : Matrix (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) (Fin X.B.I.n) X.B.I.E) (G' : Matrix (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) X.B.I.E), Q * Qi = 1 ∧ Qi * Q = 1 ∧ (∀ j i, Q i (Sum.inl j) = X.crd (qFr wt j) i) ∧ (∀ a i, Q i (Sum.inr (Sum.inl a)) = X.eR a i) ∧ (∀ a i, Q i (Sum.inr (Sum.inr (Sum.inl a))) = X.fR a i) ∧ (∀ i, Q i (Sum.inr (Sum.inr (Sum.inr ()))) = X.zR u i) ∧ IsUnit G'.det ∧ (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q = Matrix.fromBlocks ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm) 0 0 G' := by
  intro D X u wt hw
  classical
  let Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E :=
    Matrix.of fun i k => X.crd (famQ X u wt k) i
  have hiso := hw.1

  have hM : (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q =
      Matrix.fromBlocks ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm) 0 0 (gramR X u) := by
    ext k l
    rw [gram_entry]
    apply X.ιE.injective
    rw [show (fun i => Q i k) = X.crd (famQ X u wt k) from rfl, show (fun i => Q i l) = X.crd (famQ X u wt l) from rfl,
      hform_crd_setting]
    rcases k with a | k <;> rcases l with b | l
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, RingEquiv.apply_symm_apply]
      exact hT_qFr_qFr wt hiso a b
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]
      exact hT_qFr_rest X u wt hw a l
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
      exact hT_symm_zero (hT_qFr_rest X u wt hw b k)
    · simp only [Matrix.fromBlocks_apply₂₂, gramR, Matrix.of_apply, RingEquiv.apply_symm_apply]
      rfl

  have hA : ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).det ≠ 0 := by
    have h1 : ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).det =
        X.ιE.symm.toRingHom (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).det := by
      rw [RingHom.map_det]; rfl
    rw [h1]
    refine (map_ne_zero _).2 ?_
    unfold Formalism.L2.Forms.gramN
    rw [Matrix.det_reindex_self]
    exact hspace_gram_det_ne _
  have hG : IsUnit (gramR X u).det := Matrix.isUnit_det_of_right_inverse (gramR_mul_inv X u)
  have hMu : IsUnit ((Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q).det := by
    rw [hM, Matrix.det_fromBlocks_zero₂₁]
    exact (isUnit_iff_ne_zero.2 hA).mul hG

  have hcard : Fintype.card (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) = X.B.I.n := by
    rw [X.n_eq, ← dimS_eq, Formalism.BasicNotions.Ranks.N_zero]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  let σ := Fintype.equivFinOfCardEq hcard
  let P := Q.submatrix σ id
  have hQ : Q = P.submatrix σ.symm id := by
    ext i k; simp [P]
  have hconj : (Q.map (starRingEnd X.B.I.E))ᵀ = Qᴴ := by
    ext i k
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    exact starRingEnd_apply _
  have hPJ : (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q = Pᴴ * X.B.I.J.submatrix σ σ * P := by
    have hJ : X.B.I.J = (X.B.I.J.submatrix σ σ).submatrix σ.symm σ.symm := by
      simp [Matrix.submatrix_submatrix]
    rw [hconj, hQ, Matrix.conjTranspose_submatrix]
    conv_lhs => rw [hJ]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hP : IsUnit P.det := by
    rw [hPJ, Matrix.det_mul, Matrix.det_mul] at hMu
    exact isUnit_of_mul_isUnit_right hMu
  refine ⟨Q, (P⁻¹).submatrix id σ.symm, gramR X u, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, hG, hM⟩
  · rw [hQ, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_nonsing_inv _ hP,
      Matrix.submatrix_one_equiv]
  · rw [hQ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hP, Matrix.submatrix_id_id]
end GlobalTheory.St
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.St.G.Stabk
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
theorem mem_span_q (hw : WittX X u wt) (y : (VS D).V) (he : ∀ a, (VS D).hT (X.eX a) y = 0)
    (hf : ∀ a, (VS D).hT (X.fY a) y = 0) (hz : (VS D).hT (X.zu u) y = 0) :
    ∃ w : Fin (D.R.N 0) → D.host.E, y = ∑ j, w j • qFr wt j := by
  obtain ⟨Q, Qi, G', hQQi, -, hq, hQe, hQf, hQz, -, -⟩ := qFrame_basis_gram D X u wt hw
  have crd_smul' : ∀ (c : D.host.E) (v : (VS D).V), X.crd (c • v) = X.ιE.symm c • X.crd v := fun c v => by
    funext i
    simp only [HidaSetting.crd, crdOf, Pi.smul_apply, map_smul, Finsupp.coe_smul, smul_eq_mul, map_mul]
  have crd_sum' : ∀ (f : (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) → (VS D).V),
      X.crd (∑ k, f k) = ∑ k, X.crd (f k) := by
    intro f
    funext i
    simp only [HidaSetting.crd, crdOf, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have crd_inj : ∀ v w : (VS D).V, X.crd v = X.crd w → v = w := by
    intro v w h
    apply X.bas.repr.injective
    ext i
    have h' := congrFun h i
    simpa [HidaSetting.crd, crdOf] using h'
  have hcol : ∀ k i, X.crd (famQ X u wt k) i = Q i k := by
    intro k i
    rcases k with j | a | a | ⟨⟩
    · exact (hq j i).symm
    · exact (hQe a i).symm
    · exact (hQf a i).symm
    · exact (hQz i).symm
  set t := Qi *ᵥ X.crd y with ht
  have h1 : X.crd y = Q *ᵥ t := by
    rw [ht, Matrix.mulVec_mulVec, hQQi, Matrix.one_mulVec]
  have hv : X.crd (∑ k, X.ιE (t k) • famQ X u wt k) = X.crd y := by
    rw [crd_sum', h1]
    funext i
    simp only [crd_smul', RingEquiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hy' : y = ∑ k, X.ιE (t k) • famQ X u wt k := (crd_inj _ _ hv).symm
  have hqe : ∀ j b, (VS D).hT (X.eX b) (qFr wt j) = 0 := fun j b =>
    hT_symm_zero (hT_qFr_rest X u wt hw j (Sum.inl b))
  have hqf : ∀ j b, (VS D).hT (X.fY b) (qFr wt j) = 0 := fun j b =>
    hT_symm_zero (hT_qFr_rest X u wt hw j (Sum.inr (Sum.inl b)))
  have hqz : ∀ j, (VS D).hT (X.zu u) (qFr wt j) = 0 := fun j =>
    hT_symm_zero (hT_qFr_rest X u wt hw j (Sum.inr (Sum.inr ())))
  have hF : ∀ b, X.ιE (t (Sum.inr (Sum.inr (Sum.inl b)))) = 0 := by
    intro b
    have h0 := he b
    rw [hy'] at h0
    simp [map_sum, Fintype.sum_sum_type, famQ, hqe, X.ee, X.ef, (X.zu_orth u b).1] at h0
    simpa using h0
  have hE : ∀ b, X.ιE (t (Sum.inr (Sum.inl b))) = 0 := by
    intro b
    have h0 := hf b
    rw [hy'] at h0
    simp [map_sum, Fintype.sum_sum_type, famQ, hqf, X.ff, hT_fe, (X.zu_orth u b).2] at h0
    simpa using h0
  have hZ : ∀ x : Unit, X.ιE (t (Sum.inr (Sum.inr (Sum.inr x)))) = 0 := by
    intro x
    cases x
    have h0 := hz
    rw [hy'] at h0
    simp [map_sum, Fintype.sum_sum_type, famQ, hqz, hT_ze, hT_zf, hT_zz_ne X u] at h0
    simpa using h0
  refine ⟨fun j => X.ιE (t (Sum.inl j)), ?_⟩
  conv_lhs => rw [hy']
  simp [Fintype.sum_sum_type, famQ, hE, hF, hZ]
end GlobalTheory.St.G.Stabk
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.St.G.MidLat
theorem GlobalTheory.St.G.midLat_selfDual_pairing : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), (∀ y : (VS D).V, (∀ a, (VS D).hT (X.eX a) y = 0 ∧ (VS D).hT (X.fY a) y = 0) → ((y ∈ (VS D).L0 ↔ y ∈ X.Lb) ∧ ((∀ x ∈ X.Lb, (VS D).hT x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) → y ∈ X.Lb))) ∧ (∃ x ∈ X.Lb, (VS D).hT (X.zu u) x = 1) ∧ ∀ y ∈ (VS D).L0, y - ∑ a, (VS D).hT (X.fY a) y • X.eX a - ∑ a, (VS D).hT (X.eX a) y • X.fY a ∈ X.Lb := by
  intro D X u
  have hprjL : ∀ y ∈ (VS D).L0, prj X.eX X.fY y ∈ X.Lb := by
    intro y hy
    rw [X.Lam_split] at hy
    obtain ⟨y1, hy1, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨s, hs, l, hl, rfl⟩ := Submodule.mem_sup.1 hy1
    have hs' := latSpanS_le_span _ _ hs
    have ht' := latSpanS_le_span _ _ ht
    rw [map_add, map_add, prj_spanE X.ee X.ef hs', prj_spanF X.ff X.ef ht', zero_add, add_zero,
      prj_perp (fun a => X.Lb_perp l hl a)]
    exact hl
  have hLbL : X.Lb ≤ (VS D).L0 := by
    rw [X.Lam_split]; exact le_sup_right.trans le_sup_left
  have h1 : ∀ y : (VS D).V, (∀ a, (VS D).hT (X.eX a) y = 0 ∧ (VS D).hT (X.fY a) y = 0) →
      ((y ∈ (VS D).L0 ↔ y ∈ X.Lb) ∧
        ((∀ x ∈ X.Lb, (VS D).hT x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) → y ∈ X.Lb)) := by
    intro y hy
    refine ⟨⟨fun h => ?_, fun h => hLbL h⟩, fun hint => ?_⟩
    · have := hprjL y h; rwa [prj_perp hy] at this
    · have hU : Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 = (VS D).L0 := (VS D).baseLattice_isUnimodular
      have hyL : y ∈ (VS D).L0 := by
        rw [← hU]
        simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap,
          LinearMap.restrictScalars_apply, Submodule.mem_one]
        intro x hx
        obtain ⟨o, ho⟩ := hint _ (hprjL x hx)
        exact ⟨o, by rw [ho, pair_prj hy]⟩
      have := hprjL y hyL; rwa [prj_perp hy] at this
  refine ⟨h1, ?_, fun y hy => ?_⟩

  · let σ : 𝓞 D.host.E →+* 𝓞 D.host.E := RingOfIntegers.mapRingHom (starRingEnd D.host.E)
    have hσ : ∀ o : 𝓞 D.host.E, ((σ o : 𝓞 D.host.E) : D.host.E) = star (o : D.host.E) := fun o => rfl
    let J : Ideal (𝓞 D.host.E) :=
      (LinearMap.range (((VS D).hT (X.zu u)).restrictScalars (𝓞 D.host.E) ∘ₗ X.Lb.subtype)).comap
        (Algebra.linearMap (𝓞 D.host.E) D.host.E)
    have hJ : ∀ o, o ∈ J ↔ ∃ x ∈ X.Lb, (VS D).hT (X.zu u) x = (o : D.host.E) := by
      intro o
      simp only [J, Submodule.mem_comap, LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, LinearMap.restrictScalars_apply, Algebra.linearMap_apply, Subtype.exists,
        exists_prop]
    by_cases hJt : J = ⊤
    · obtain ⟨x, hx, hx1⟩ := (hJ 1).1 (hJt ▸ Submodule.mem_top)
      exact ⟨x, hx, by rw [hx1]; simp⟩
    exfalso
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJt
    have hM0 : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)
    obtain ⟨c, hc, hc1⟩ := FractionalIdeal.exists_notMem_one_of_ne_bot (K := D.host.E) hM0 hM.ne_top
    have hc' := (FractionalIdeal.mem_inv_iff (by rwa [ne_eq, FractionalIdeal.coeIdeal_eq_zero])).1 hc
    have hU : Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 = (VS D).L0 := (VS D).baseLattice_isUnimodular
    have hzL : X.zu u ∈ X.Lb := X.zu_Lb u
    have hwperp : ∀ a, (VS D).hT (X.eX a) (star c • X.zu u) = 0 ∧ (VS D).hT (X.fY a) (star c • X.zu u) = 0 := by
      intro a
      exact ⟨by rw [map_smul, smul_eq_mul, (X.zu_orth u a).1, mul_zero],
        by rw [map_smul, smul_eq_mul, (X.zu_orth u a).2, mul_zero]⟩
    have hwLb : star c • X.zu u ∈ X.Lb := by
      refine (h1 _ hwperp).2 ?_
      intro x hx
      have hxd : x ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 := by rw [hU]; exact hLbL hx
      simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap,
        LinearMap.restrictScalars_apply, Submodule.mem_one] at hxd
      obtain ⟨o, ho⟩ := hxd (X.zu u) (hLbL hzL)
      have hoM : o ∈ M := hJM ((hJ o).2 ⟨x, hx, ho.symm⟩)
      obtain ⟨o', ho'⟩ := (FractionalIdeal.mem_one_iff _).1
        (hc' _ ((FractionalIdeal.mem_coeIdeal _).2 ⟨o, hoM, rfl⟩))
      refine ⟨σ o', ?_⟩
      change ((σ o' : 𝓞 D.host.E) : D.host.E) = _
      rw [hσ]
      change star (algebraMap (𝓞 D.host.E) D.host.E o') = _
      rw [ho', map_smul, smul_eq_mul, ← hconj (X.zu u) x, ← ho, star_mul, mul_comm]
    have hprim := (X.Fu_fixed u).2.2.2.2 (star c)
    dsimp only at hprim
    rw [X.flagZVector u] at hprim
    have horth : star c • X.zu u ∈ Formalism.MainNotions.S.Lat.orth (Formalism.MainNotions.S.Lat.hS D)
        (Formalism.MainNotions.S.Lat.Xsp (⟨X.Fu u, X.zu u⟩ : Formalism.MainNotions.S.Lat.LFlag (VS D) D.R.rS (((D.mem u).A.T : ℕ) : D.host.E))) := by
      simp only [Formalism.MainNotions.S.Lat.orth, Submodule.mem_iInf, LinearMap.mem_ker]
      intro x hx
      have hX : Formalism.MainNotions.S.Lat.Xsp (⟨X.Fu u, X.zu u⟩ : Formalism.MainNotions.S.Lat.LFlag (VS D) D.R.rS (((D.mem u).A.T : ℕ) : D.host.E))
          = Submodule.span D.host.E (Set.range X.eX) := by
        show Submodule.span D.host.E (Set.range (X.Fu u).e) = _
        rw [X.Fu_e u]
      rw [hX] at hx
      have hle : Submodule.span D.host.E (Set.range X.eX) ≤ LinearMap.ker ((VS D).hT (star c • X.zu u)) :=
        Submodule.span_le.2 (by
          rintro _ ⟨a, rfl⟩
          show (VS D).hT (star c • X.zu u) (X.eX a) = 0
          rw [← hconj, (hwperp a).1, star_zero])
      have := hle hx
      rw [LinearMap.mem_ker] at this
      rw [← hconj, this, star_zero]
    obtain ⟨o, ho⟩ := hprim ⟨Submodule.mem_sup_left ⟨hLbL hwLb, horth⟩, horth⟩
    apply hc1
    refine (FractionalIdeal.mem_one_iff _).2 ⟨σ o, ?_⟩
    change ((σ o : 𝓞 D.host.E) : D.host.E) = c
    rw [hσ, ho, star_star]
  · have := hprjL y hy; rwa [prj_apply] at this
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.middleLattice_selfDual_anisotropic_pairing : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), (∀ y : (VS D).V, (∀ a, (VS D).hT (X.eX a) y = 0 ∧ (VS D).hT (X.fY a) y = 0) → ((y ∈ (VS D).L0 ↔ y ∈ X.Lb) ∧ ((∀ x ∈ X.Lb, (VS D).hT x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) → y ∈ X.Lb))) ∧ (∃ x ∈ X.Lb, (VS D).hT (X.zu u) x = 1) ∧ ∀ y ∈ (VS D).L0, y - ∑ a, (VS D).hT (X.fY a) y • X.eX a - ∑ a, (VS D).hT (X.eX a) y • X.fY a ∈ X.Lb := by
  first | exact @GlobalTheory.St.G.midLat_selfDual_pairing | exact GlobalTheory.St.G.midLat_selfDual_pairing | (intros; apply GlobalTheory.St.G.midLat_selfDual_pairing <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.St.G.Stabk
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
theorem decomp (hw : WittX X u wt) {x₀ : (VS D).V} (hx₀ : x₀ ∈ X.Lb) (h1 : (VS D).hT (X.zu u) x₀ = 1)
    {y : (VS D).V} (hy : y ∈ (VS D).L0) :
    ∃ (c c' : Fin D.R.rS → D.host.E) (s : X.B.I.E) (w : Fin (D.R.N 0) → D.host.E),
      s ∈ (algebraMap (𝓞 X.B.I.E) X.B.I.E).range ∧ w ∈ Mq wt ∧
      y = ∑ a, c a • X.eX a + ∑ a, c' a • X.fY a + X.ιE s • x₀ + ∑ j, w j • qFr wt j := by
  obtain ⟨-, -, hsplit⟩ := GlobalTheory.T.middleLattice_selfDual_anisotropic_pairing D X u
  have hLb_L0 : X.Lb ≤ (VS D).L0 := by
    rw [X.Lam_split]
    exact le_sup_right.trans le_sup_left
  have hint : ∀ a ∈ (VS D).L0, ∀ b ∈ (VS D).L0,
      (VS D).hT a b ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro a ha b hb
    have hu := (VS D).baseLattice_isUnimodular
    unfold Formalism.HermitianLatticesTheory.IsUnimodular at hu
    have hb' : b ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 := by rw [hu]; exact hb
    unfold Formalism.HermitianLatticesTheory.dual Formalism.E.hdual at hb'
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.restrictScalars_apply] at hb'
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 (hb' a ha)
    exact ⟨o, ho⟩
  have hy'Lb := hsplit y hy
  generalize hY : y - ∑ a, (VS D).hT (X.fY a) y • X.eX a - ∑ a, (VS D).hT (X.eX a) y • X.fY a = y' at hy'Lb
  obtain ⟨o, ho⟩ := hint _ (hLb_L0 (X.zu_Lb u)) _ (hLb_L0 hy'Lb)
  have hperp : ∀ a, (VS D).hT (X.eX a) (y' - (VS D).hT (X.zu u) y' • x₀) = 0 := by
    intro a
    rw [map_sub, map_smul, (X.Lb_perp _ hy'Lb a).1, (X.Lb_perp _ hx₀ a).1, smul_zero, sub_zero]
  have hperp' : ∀ a, (VS D).hT (X.fY a) (y' - (VS D).hT (X.zu u) y' • x₀) = 0 := by
    intro a
    rw [map_sub, map_smul, (X.Lb_perp _ hy'Lb a).2, (X.Lb_perp _ hx₀ a).2, smul_zero, sub_zero]
  have hzp : (VS D).hT (X.zu u) (y' - (VS D).hT (X.zu u) y' • x₀) = 0 := by
    rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
  obtain ⟨w, hw'⟩ := mem_span_q X u wt hw _ hperp hperp' hzp
  have hs : (VS D).hT (X.zu u) y' • x₀ ∈ X.Lb := by
    rw [← ho, algebraMap_smul]
    exact X.Lb.smul_mem o hx₀
  refine ⟨fun a => (VS D).hT (X.fY a) y, fun a => (VS D).hT (X.eX a) y,
    X.ιE.symm ((VS D).hT (X.zu u) y'), w, ?_, ?_, ?_⟩
  · refine ⟨NumberField.RingOfIntegers.mapRingEquiv X.ιE.symm o, ?_⟩
    rw [← ho]
    rfl
  · unfold Mq
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Fintype.linearCombination_apply, ← hw']
    exact hLb_L0 (X.Lb.sub_mem hy'Lb hs)
  · rw [RingEquiv.apply_symm_apply, ← hw', ← hY]
    abel
end GlobalTheory.St.G.Stabk
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.columnWittFrame_basis_blockGram : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∃ (Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E) (Qi : Matrix (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) (Fin X.B.I.n) X.B.I.E) (G' : Matrix (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) X.B.I.E), Q * Qi = 1 ∧ Qi * Q = 1 ∧ (∀ j i, Q i (Sum.inl j) = X.crd (qFr wt j) i) ∧ (∀ a i, Q i (Sum.inr (Sum.inl a)) = X.eR a i) ∧ (∀ a i, Q i (Sum.inr (Sum.inr (Sum.inl a))) = X.fR a i) ∧ (∀ i, Q i (Sum.inr (Sum.inr (Sum.inr ()))) = X.zR u i) ∧ IsUnit G'.det ∧ (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q = Matrix.fromBlocks ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm) 0 0 G' := by
  first | exact @GlobalTheory.St.qFrame_basis_gram | exact GlobalTheory.St.qFrame_basis_gram | (intros; apply GlobalTheory.St.qFrame_basis_gram <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem frame_indep (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) {R : Type} [CommRing R] (φ : X.B.I.E →+* R) (c : Fin (D.R.N 0) → R)
    (h : ∀ i, ∑ j, c j * φ (X.crd (qFr wt j) i) = 0) : c = 0 := by
  obtain ⟨Q, Qi, G', -, hQiQ, hq, -, -, -, -, -⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  let v : (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) → R := Sum.elim c 0
  have h0 : (Q.map φ) *ᵥ v = 0 := by
    funext i
    simp only [v, Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← h i]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hq, mul_comm]
  have h1 : v = 0 := by
    have hone : (Qi.map φ * Q.map φ) *ᵥ v = v := by
      rw [← Matrix.map_mul, hQiQ, Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec]
    rw [← hone, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  funext j
  have := congrFun h1 (Sum.inl j)
  simpa [v] using this
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem embA_injective (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F) :
    Function.Injective (embA X wt ιA) := by
  intro a b hab
  have h := frame_indep X u wt hW (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))
    (fun j => ιA.symm (a j - b j)) (fun i => by
      have := congrFun hab i
      rw [embA_apply, embA_apply] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, this, sub_self])
  funext j
  have := congrFun h j
  simpa [sub_eq_zero] using this
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem hform_qFr (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (i j : Fin (D.R.N 0)) :
    Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.crd (qFr wt i)) (X.crd (qFr wt j)) =
      X.ιE.symm (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _) i j) := by
  obtain ⟨Q, Qi, G', -, -, hq, -, -, -, -, hG⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  have hc : ∀ j, X.crd (qFr wt j) = fun k => Q k (Sum.inl j) := fun j => funext fun k => (hq j k).symm
  rw [hc, hc, hform_cols, hG, Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem hA_embA (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
    (hι : IsAdeleIso X ιA) (x y : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    ιA (hA X.B.I (embA X wt ιA x) (embA X wt ιA y)) =
      hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) x y := by
  unfold embA qA
  rw [hA_sum]
  simp only [hform_qFr X u wt hW, map_sum, map_mul, GlobalTheory.T.integralFiniteAdeleIso_commutes_with_conjugation D X ιA hι, RingEquiv.apply_symm_apply,
    hι.1]
  simp only [hR, Formalism.UG.hform, Matrix.map_apply]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem hform_orth (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (j : Fin (D.R.N 0)) :
    (∀ a, Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.eR a) (X.crd (qFr wt j)) = 0) ∧
    (∀ a, Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.fR a) (X.crd (qFr wt j)) = 0) ∧
    Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.zR u) (X.crd (qFr wt j)) = 0 := by
  obtain ⟨Q, Qi, G', -, -, hq, he, hf, hz, -, hG⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  have hc : X.crd (qFr wt j) = fun k => Q k (Sum.inl j) := funext fun k => (hq j k).symm
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · have : X.eR a = fun k => Q k (Sum.inr (Sum.inl a)) := funext fun k => (he a k).symm
    rw [hc, this, hform_cols, hG, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · have : X.fR a = fun k => Q k (Sum.inr (Sum.inr (Sum.inl a))) := funext fun k => (hf a k).symm
    rw [hc, this, hform_cols, hG, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · have : X.zR u = fun k => Q k (Sum.inr (Sum.inr (Sum.inr ()))) := funext fun k => (hz k).symm
    rw [hc, this, hform_cols, hG, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace GlobalTheory.St.G
theorem latTransport : ∀ (D : D7) (X : HidaSetting D) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), IsAdeleIso X ιA → ∀ w : Fin X.B.I.n → D.host.E ⊗[D.host.F] Ad D.host.F, w ∈ hat D.host.F ((VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E))) ↔ (fun i => ιA.symm (w i)) ∈ X.B.I.Lf := by
  intro D X ιA hA w
  obtain ⟨h1, h2⟩ := hA
  have hgen : ∀ x : X.B.I.E, ιA.symm (Formalism.UG.inclE (F := D.host.F) (Ad D.host.F) (X.ιE x)) =
      Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) x := by
    intro x; rw [RingEquiv.symm_apply_eq]; exact (h1 x).symm
  have hgen' : ∀ x : X.B.I.E, ιA (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) x) =
      Formalism.UG.inclE (F := D.host.F) (Ad D.host.F) (X.ιE x) := h1
  have hint : ∀ a, a ∈ IntAf X.B.I.F X.B.I.E ↔ ιA a ∈ OAd D.host.F D.host.E := h2
  have hL' : ∀ c : Fin X.B.I.n → D.host.E,
      c ∈ (VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E)) ↔
        (fun i => X.ιE.symm (c i)) ∈ X.B.I.L := by
    intro c
    rw [X.L_eq, Submodule.mem_comap]
    simp [Fintype.linearCombination_apply]
  constructor
  · intro hw
    change w ∈ Submodule.span _ _ at hw
    change (fun i => ιA.symm (w i)) ∈ Submodule.span _ _
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      refine Submodule.subset_span ⟨⟨fun i => X.ιE.symm (c i), (hL' c).1 hc⟩, ?_⟩
      funext i
      simp only
      rw [← hgen, RingEquiv.apply_symm_apply]
    | zero =>
      convert Submodule.zero_mem _ using 1
      funext i; simp
    | add x y _ _ hx hy =>
      have : (fun i => ιA.symm ((x + y) i)) = (fun i => ιA.symm (x i)) + (fun i => ιA.symm (y i)) := by
        funext i; simp
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have hr : ιA.symm (r : D.host.E ⊗[D.host.F] Ad D.host.F) ∈ IntAf X.B.I.F X.B.I.E := by
        rw [hint, RingEquiv.apply_symm_apply]; exact r.2
      have : (fun i => ιA.symm ((r • x) i)) = (⟨_, hr⟩ : IntAf X.B.I.F X.B.I.E) • (fun i => ιA.symm (x i)) := by
        funext i; simp [Subring.smul_def, smul_eq_mul, map_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx
  · intro hw
    change _ ∈ Submodule.span _ _ at hw
    change w ∈ Submodule.span _ _
    have key : ∀ v, v ∈ Submodule.span (IntAf X.B.I.F X.B.I.E)
        (Set.range fun x : X.B.I.L => fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) ((x : Fin X.B.I.n → X.B.I.E) i)) →
        (fun i => ιA (v i)) ∈ hat D.host.F ((VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E))) := by
      intro v hv
      change _ ∈ Submodule.span _ _
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x, rfl⟩ := hx
        refine Submodule.subset_span ⟨fun i => X.ιE ((x : Fin X.B.I.n → X.B.I.E) i), (hL' _).2 ?_, ?_⟩
        · simpa using x.2
        · funext i; simp only; rw [hgen']
      | zero =>
      convert Submodule.zero_mem _ using 1
      funext i; simp
      | add x y _ _ hx hy =>
        have : (fun i => ιA ((x + y) i)) = (fun i => ιA (x i)) + (fun i => ιA (y i)) := by
          funext i; simp
        rw [this]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hr : ιA (r : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) ∈ OAd D.host.F D.host.E := (hint _).1 r.2
        have : (fun i => ιA ((r • x) i)) = (⟨_, hr⟩ : OAd D.host.F D.host.E) • (fun i => ιA (x i)) := by
          funext i; simp [Subring.smul_def, smul_eq_mul, map_mul]
        rw [this]; exact Submodule.smul_mem _ _ hx
    have := key _ hw
    have e : (fun i => ιA (ιA.symm (w i))) = w := funext fun i => by simp
    rw [e] at this
    exact this
end GlobalTheory.St.G
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.adelicLattice_concreteData_eq_adelicSpan : ∀ (D : D7) (X : HidaSetting D) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), IsAdeleIso X ιA → ∀ w : Fin X.B.I.n → D.host.E ⊗[D.host.F] Ad D.host.F, w ∈ hat D.host.F ((VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E))) ↔ (fun i => ιA.symm (w i)) ∈ X.B.I.Lf := by
  first | exact @GlobalTheory.St.G.latTransport | exact GlobalTheory.St.G.latTransport | (intros; apply GlobalTheory.St.G.latTransport <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem mem_hat_Mq (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
    (hι : IsAdeleIso X ιA) (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf := by
  let Q' : Matrix (Fin X.B.I.n) (Fin (D.R.N 0)) D.host.E := Matrix.of fun i j => X.bas.repr (qFr wt j) i
  have hM : Mq wt = ((VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E))).comap (Q'.mulVecLin.restrictScalars (𝓞 D.host.E)) := by
    ext c
    simp only [Mq, Submodule.mem_comap, LinearMap.restrictScalars_apply, Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply]
    have hv : ∑ i, (Q' *ᵥ c) i • X.bas i = ∑ j, c j • qFr wt j := by
      calc ∑ i, (Q' *ᵥ c) i • X.bas i = ∑ i, ∑ j, c j • (X.bas.repr (qFr wt j) i • X.bas i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Q', Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_smul, smul_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm]
        _ = ∑ j, c j • ∑ i, X.bas.repr (qFr wt j) i • X.bas i := by
            rw [Finset.sum_comm]
            simp only [Finset.smul_sum]
        _ = ∑ j, c j • qFr wt j := by simp only [X.bas.sum_repr]
    rw [hv]
  have hinj : Function.Injective Q'.mulVec := by
    intro a b hab
    have h0 : Q' *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have h := frame_indep X u wt hW (RingHom.id X.B.I.E) (fun j => X.ιE.symm ((a - b) j)) (fun i => by
      have h1 := congrFun h0 i
      simp only [Q', Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
      have h2 : ∑ j, X.ιE.symm ((a - b) j) * (RingHom.id X.B.I.E) (X.crd (qFr wt j) i) =
          X.ιE.symm (∑ j, X.bas.repr (qFr wt j) i * (a - b) j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mul_comm]
        rfl
      rw [h2, h1, map_zero])
    funext j
    have := congrFun h j
    simpa [sub_eq_zero] using this
  rw [hM, (GlobalTheory.St.G.Inter.hat_comap _ _ _ _ Q' hinj _ (GlobalTheory.T.coordinateLattice_selfDual_isFullRank D X)).2 x, GlobalTheory.T.adelicLattice_concreteData_eq_adelicSpan D X ιA hι]
  have he : (fun i => ιA.symm ((Q'.map (Formalism.UG.inclE (F := D.host.F) (Ad D.host.F)) *ᵥ x) i)) = embA X wt ιA x := by
    funext i
    rw [embA_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, symm_inclE X ιA hι, Q',
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  rw [he]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem mhat_coords : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → (∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf) ∧ (∀ x y, ιA (hA X.B.I (embA X wt ιA x) (embA X wt ιA y)) = hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) x y) ∧ Function.Injective (embA X wt ιA) ∧ (∀ x a, hA X.B.I (incl X.B.I (X.eR a)) (embA X wt ιA x) = 0 ∧ hA X.B.I (incl X.B.I (X.fR a)) (embA X wt ιA x) = 0) ∧ (∀ x, hA X.B.I (incl X.B.I (X.zR u)) (embA X wt ιA x) = 0) ∧ ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (y.1.1 *ᵥ x) := by
  intro D X u wt ιA hW hι
  refine ⟨mem_hat_Mq X u wt hW ιA hι, hA_embA X u wt hW ιA hι, embA_injective X u wt hW ιA, fun x a => ?_,
    fun x => ?_, fun h y hR x => fmat_embA X u wt ιA h y hR x⟩
  · rw [hA_incl_embA, hA_incl_embA]
    constructor
    · simp [(hform_orth X u wt hW _).1 a]
    · simp [(hform_orth X u wt hW _).2.1 a]
  · rw [hA_incl_embA]
    simp [(hform_orth X u wt hW _).2.2]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → (∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf) ∧ (∀ x y, ιA (hA X.B.I (embA X wt ιA x) (embA X wt ιA y)) = hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) x y) ∧ Function.Injective (embA X wt ιA) ∧ (∀ x a, hA X.B.I (incl X.B.I (X.eR a)) (embA X wt ιA x) = 0 ∧ hA X.B.I (incl X.B.I (X.fR a)) (embA X wt ιA x) = 0) ∧ (∀ x, hA X.B.I (incl X.B.I (X.zR u)) (embA X wt ιA x) = 0) ∧ ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (y.1.1 *ᵥ x) := by
  first | exact @GlobalTheory.St.G.MHat.mhat_coords | exact GlobalTheory.St.G.MHat.mhat_coords | (intros; apply GlobalTheory.St.G.MHat.mhat_coords <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St
variable {D : D7}
theorem orth_mem_span_qFr : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V),
    WittX X u wt → ∀ y : (VS D).V, (∀ a, (VS D).hT (X.eX a) y = 0 ∧ (VS D).hT (X.fY a) y = 0) →
    (VS D).hT (X.zu u) y = 0 → ∃ d : Fin (D.R.N 0) → D.host.E, Fintype.linearCombination D.host.E (qFr wt) d = y := by
  intro D X u wt hw y hef hz
  classical
  obtain ⟨Q, Qi, G', hQQi, hQiQ, hq, he, hf, hzc, -, -⟩ := qFrame_basis_gram D X u wt hw
  have hcol : ∀ k i, Q i k = X.crd (famQ X u wt k) i := by
    rintro (j | a | a | ⟨⟩) i
    · simp [famQ, hq]
    · simp [famQ, he, HidaSetting.eR]
    · simp [famQ, hf, HidaSetting.fR]
    · simp [famQ, hzc, HidaSetting.zR]
  set c := Qi *ᵥ X.crd y with hc
  have hy : y = ∑ k, X.ιE (c k) • famQ X u wt k := by
    apply crd_injective X
    rw [crd_sum_smul]
    have : Q *ᵥ c = X.crd y := by rw [hc, Matrix.mulVec_mulVec, hQQi, Matrix.one_mulVec]
    rw [← this]
    funext i
    simp only [Matrix.mulVec, dotProduct, hcol]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hy
  simp only [famQ, Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton] at hy
  have hqe : ∀ j b, (VS D).hT (X.eX b) (qFr wt j) = 0 := fun j b =>
    hT_symm_zero (hT_qFr_rest X u wt hw j (Sum.inl b))
  have hqf : ∀ j b, (VS D).hT (X.fY b) (qFr wt j) = 0 := fun j b =>
    hT_symm_zero (hT_qFr_rest X u wt hw j (Sum.inr (Sum.inl b)))
  have hqz : ∀ j, (VS D).hT (X.zu u) (qFr wt j) = 0 := fun j =>
    hT_symm_zero (hT_qFr_rest X u wt hw j (Sum.inr (Sum.inr ())))

  have c2 : ∀ b, X.ιE (c (Sum.inr (Sum.inr (Sum.inl b)))) = 0 := by
    intro b
    have h := (hef b).1
    rw [hy] at h
    simpa [map_add, map_sum, hqe, X.ee, X.ef, (X.zu_orth u b).1] using h
  have c1 : ∀ b, X.ιE (c (Sum.inr (Sum.inl b))) = 0 := by
    intro b
    have h := (hef b).2
    rw [hy] at h
    simpa [map_add, map_sum, hqf, X.ff, hT_fe, (X.zu_orth u b).2] using h
  have c3 : X.ιE (c (Sum.inr (Sum.inr (Sum.inr ())))) = 0 := by
    have h := hz
    rw [hy] at h
    simp [map_add, map_sum, hqz, hT_ze, hT_zf] at h
    rw [h.resolve_right (hT_zz_ne X u), map_zero]
  refine ⟨fun j => X.ιE (c (Sum.inl j)), ?_⟩
  rw [hy, Fintype.linearCombination_apply]
  simp [c1, c2, c3]
end GlobalTheory.St
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.orthogonal_hyperbolicFrame_anisotropic_mem_span_transported : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∀ y : (VS D).V, (∀ a, (VS D).hT (X.eX a) y = 0 ∧ (VS D).hT (X.fY a) y = 0) → (VS D).hT (X.zu u) y = 0 → ∃ d : Fin (D.R.N 0) → D.host.E, Fintype.linearCombination D.host.E (qFr wt) d = y := by
  first | exact @GlobalTheory.St.orth_mem_span_qFr | exact GlobalTheory.St.orth_mem_span_qFr | (intros; apply GlobalTheory.St.orth_mem_span_qFr <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G
set_option maxHeartbeats 2000000
theorem mlat_main (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) : TLat (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (D.mem u).A.T D.R.f (Mq wt) ∧ ∃ x₀ ∈ X.Lb, (VS D).hT (X.zu u) x₀ = 1 ∧ ∃ d ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt), Fintype.linearCombination D.host.E (qFr wt) d = x₀ + (((D.mem u).A.T : D.host.E))⁻¹ • X.zu u ∧ ∀ y ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt), ∃ a : 𝓞 D.host.E, y - (a : D.host.E) • d ∈ Mq wt := by
  obtain ⟨hLb, ⟨x₀, hx₀Lb, hx₀z⟩, -⟩ := GlobalTheory.T.middleLattice_selfDual_anisotropic_pairing D X u
  have hWc := GlobalTheory.T.orthogonal_hyperbolicFrame_anisotropic_mem_span_transported D X u wt hW
  set T : ℕ := (D.mem u).A.T with hTdef
  set φ := Fintype.linearCombination D.host.E (qFr wt) with hφ
  set h := (VS D).hT with hh
  set z := X.zu u with hz
  have hT0 : (T : D.host.E) ≠ 0 := mlat_T_ne
  have hzz : h z z = -(T : D.host.E) := X.zu_norm u
  have hzLb : z ∈ X.Lb := X.zu_Lb u
  have hx0L0 := mlat_Lb_le hx₀Lb
  have hzL0 := mlat_Lb_le hzLb
  have hx₀z' : h x₀ z = 1 := by rw [hh, mlat_symm, ← hh, hx₀z, map_one]
  have hTstar : starRingEnd D.host.E ((T : D.host.E)⁻¹) = (T : D.host.E)⁻¹ := by simp
  set w₀ := x₀ + (T : D.host.E)⁻¹ • z with hw₀
  have hw0e : ∀ a, h (X.eX a) w₀ = 0 ∧ h (X.fY a) w₀ = 0 := by
    intro a
    simp [w₀, (X.Lb_perp _ hx₀Lb a).1, (X.Lb_perp _ hx₀Lb a).2, (X.zu_orth u a).1, (X.zu_orth u a).2, h, z]
  have hw0z : h z w₀ = 0 := by
    simp only [w₀, map_add, map_smul, hx₀z, hzz, smul_eq_mul]
    field_simp; ring
  obtain ⟨d, hd⟩ := hWc w₀ hw0e hw0z
  have hmem : ∀ x, x ∈ Mq wt ↔ φ x ∈ (VS D).L0 := fun x => Iff.rfl
  have hmemLb : ∀ x, x ∈ Mq wt ↔ φ x ∈ X.Lb := fun x => (hmem x).trans ((hLb (φ x) (mlat_lc_perp hW x).1).1)
  have hdual : ∀ y, y ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt) ↔
      ∀ x ∈ Mq wt, h (φ x) (φ y) ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro y
    rw [mlat_mem_dualL]
    simp only [dualSet, Set.mem_setOf_eq, hh, hφ, mlat_hT_lc hW]

  have hperp0 : ∀ x, h (φ x) z = 0 := fun x => by rw [hh, mlat_symm, ← hh, (mlat_lc_perp hW x).2, map_zero]
  have hsmulLb : ∀ (c : D.host.E), c ∈ (algebraMap (𝓞 D.host.E) D.host.E).range → ∀ v ∈ X.Lb, c • v ∈ X.Lb := by
    rintro c ⟨c', rfl⟩ v hv
    rw [algebraMap_smul]; exact X.Lb.smul_mem c' hv
  have hsmulM : ∀ (c : D.host.E), c ∈ (algebraMap (𝓞 D.host.E) D.host.E).range → ∀ v ∈ Mq wt, c • v ∈ Mq wt := by
    rintro c ⟨c', rfl⟩ v hv
    rw [algebraMap_smul]; exact (Mq wt).smul_mem c' hv

  have hC : ∀ y ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt),
      (T : D.host.E) * h x₀ (φ y) ∈ (algebraMap (𝓞 D.host.E) D.host.E).range ∧
        y - ((T : D.host.E) * h x₀ (φ y)) • d ∈ Mq wt := by
    intro y hy
    have hYp := mlat_lc_perp hW y
    set Y := φ y with hY
    set Y' := Y - h x₀ Y • z with hY'
    have hY'perp : ∀ a, h (X.eX a) Y' = 0 ∧ h (X.fY a) Y' = 0 := by
      intro a
      simp [Y', (hYp.1 a).1, (hYp.1 a).2, (X.zu_orth u a).1, (X.zu_orth u a).2, h, z]
    have hY'Lb : Y' ∈ X.Lb := by
      refine (hLb Y' hY'perp).2 fun x hx => ?_
      set c := h z x with hc
      have hcint : c ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := selfDual_lattice_hermitian_form_integral hzL0 (mlat_Lb_le hx)
      set m := x - c • x₀ with hm
      have hmLb : m ∈ X.Lb := X.Lb.sub_mem hx (hsmulLb c hcint x₀ hx₀Lb)
      have hmz : h z m = 0 := by simp [m, map_sub, map_smul, hx₀z, c]
      obtain ⟨xm, hxm⟩ := hWc m (X.Lb_perp m hmLb) hmz
      have hxmM : xm ∈ Mq wt := (hmemLb xm).2 (hxm ▸ hmLb)
      have h1 : h m Y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
        rw [← hxm]; exact (hdual y).1 hy xm hxmM
      have hmz' : h m z = 0 := by rw [hh, mlat_symm, ← hh, hmz, map_zero]
      have hx' : x = m + c • x₀ := by simp [m]
      rw [hx']
      have e : h (m + c • x₀) Y' = h m Y := by
        simp only [Y', map_add, map_smulₛₗ, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hmz', hx₀z', smul_eq_mul, RingHom.id_apply]
        ring
      rw [e]; exact h1
    have hYz : h z Y = 0 := hYp.2
    have hb : h z Y' = (T : D.host.E) * h x₀ Y := by
      simp only [Y', map_sub, map_smul, hYz, hzz, smul_eq_mul]; ring
    have hbint : (T : D.host.E) * h x₀ Y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range :=
      hb ▸ selfDual_lattice_hermitian_form_integral hzL0 (mlat_Lb_le hY'Lb)
    refine ⟨hbint, (hmemLb _).2 ?_⟩
    have hbT : (T : D.host.E) * h x₀ Y * (T : D.host.E)⁻¹ = h x₀ Y := by field_simp
    have e : φ (y - ((T : D.host.E) * h x₀ Y) • d) = Y' - ((T : D.host.E) * h x₀ Y) • x₀ := by
      rw [map_sub, map_smul, hd, ← hY]
      simp only [Y', w₀, smul_add, smul_smul, hbT]
      abel
    rw [e]
    exact X.Lb.sub_mem hY'Lb (hsmulLb _ hbint x₀ hx₀Lb)
  have hdD : d ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt) := by
    refine (hdual d).2 fun x hx => ?_
    rw [hd]
    simp only [w₀, map_add, map_smul, hperp0, smul_zero, add_zero]
    exact selfDual_lattice_hermitian_form_integral ((hmem x).1 hx) hx0L0
  have hTd : (T : D.host.E) • d ∈ Mq wt := by
    refine (hmem _).2 ?_
    rw [map_smul, hd]
    simp only [w₀, smul_add, smul_smul, mul_inv_cancel₀ hT0, one_smul]
    refine (VS D).L0.add_mem ?_ hzL0
    rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx0L0 T
  have hw0w0 : h w₀ w₀ = h x₀ x₀ + (T : D.host.E)⁻¹ := by
    simp only [w₀, map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, map_smul, hx₀z, hx₀z', hzz,
      hTstar, smul_eq_mul]
    field_simp; ring

  have hint : ∀ x ∈ Mq wt, x ∈ dualSet (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E)
      (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt) := by
    intro x hx x' hx'
    rw [← mlat_hT_lc hW]
    exact selfDual_lattice_hermitian_form_integral ((hmem _).1 hx') ((hmem _).1 hx)
  have hnorm : Formalism.UG.hform (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) d d -
      ((T : D.host.E))⁻¹ ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    rw [← mlat_hT_lc hW, hd, ← hh, hw0w0, add_sub_cancel_right]
    exact selfDual_lattice_hermitian_form_integral hx0L0 hx0L0
  have hLat : IsLat (Mq wt) := by
    refine ⟨?_, ?_⟩
    · haveI : IsNoetherian (𝓞 D.host.E) (VS D).L0 := isNoetherian_of_fg_of_noetherian _ (VS D).standardTuple_isLattice.fg
      let f : Mq wt →ₗ[𝓞 D.host.E] (VS D).L0 :=
        LinearMap.codRestrict (VS D).L0 ((φ.restrictScalars (𝓞 D.host.E)).comp (Mq wt).subtype) (fun x => x.2)
      refine Module.Finite.of_injective f ?_
      intro a b hab
      apply Subtype.ext
      apply mlat_inj hW
      exact congrArg Subtype.val hab
    · rw [eq_top_iff]
      intro y _
      have hspan := (VS D).standardTuple_isLattice.span_eq_top
      obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 D.host.E)) D.host.E
        ((VS D).L0 : Set (VS D).V) (φ y) (by rw [hspan]; trivial)
      rw [Submodule.span_eq, Submonoid.smul_def] at ht
      have htM : ((t : 𝓞 D.host.E)) • y ∈ Mq wt := by
        refine (hmem _).2 ?_
        rw [← algebraMap_smul D.host.E (t : 𝓞 D.host.E) y, map_smul, algebraMap_smul]
        exact ht
      have ht0 : algebraMap (𝓞 D.host.E) D.host.E t ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)).2 (nonZeroDivisors.ne_zero t.2)
      have e : y = (algebraMap (𝓞 D.host.E) D.host.E t)⁻¹ • ((t : 𝓞 D.host.E) • y) := by
        rw [← algebraMap_smul D.host.E (t : 𝓞 D.host.E) y, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span htM)
  have hkill : ∀ y ∈ dualSet (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E)
      (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt), (T : D.host.E) • y ∈ Mq wt := by
    intro y hy
    obtain ⟨hb, hyM⟩ := hC y (Submodule.subset_span hy)
    have e : (T : D.host.E) • y = (T : D.host.E) • (y - ((T : D.host.E) * h x₀ (φ y)) • d) +
        ((T : D.host.E) * h x₀ (φ y)) • ((T : D.host.E) • d) := by
      rw [smul_sub, smul_smul, smul_smul, mul_comm]; abel
    rw [e]
    refine (Mq wt).add_mem ?_ (hsmulM _ hb _ hTd)
    rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hyM T

  have hidx : (Mq wt).toAddSubgroup.relIndex
      (dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt)).toAddSubgroup = T ^ (2 * D.R.f) := by
    have key : ∀ y ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt),
        ∃ b : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E b = (T : D.host.E) * h x₀ (φ y) :=
      fun y hy => (hC y hy).1
    choose B hB using key
    have hinjO := IsFractionRing.injective (𝓞 D.host.E) D.host.E
    let ψ : (dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt)).toAddSubgroup →+
        (𝓞 D.host.E ⧸ Ideal.span {((T : ℕ) : 𝓞 D.host.E)}) :=
      AddMonoidHom.mk' (fun y => Ideal.Quotient.mk _ (B y.1 y.2)) (by
        intro a b
        rw [← map_add]
        congr 1
        apply hinjO
        simp only [hB, map_add, AddSubgroup.coe_add, mul_add])
    have hψ : ∀ y, ψ y = Ideal.Quotient.mk _ (B y.1 y.2) := fun y => rfl
    have hsurj : Function.Surjective ψ := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have had := Submodule.smul_mem (dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt)) a hdD
      obtain ⟨e, he⟩ : h x₀ x₀ ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := selfDual_lattice_hermitian_form_integral hx0L0 hx0L0
      refine ⟨⟨_, had⟩, ?_⟩
      rw [hψ, Ideal.Quotient.eq, Ideal.mem_span_singleton']
      refine ⟨a * e, hinjO ?_⟩
      have hBa := hB (a • d) had
      have hφa : φ (a • d) = algebraMap (𝓞 D.host.E) D.host.E a • w₀ := by
        rw [← algebraMap_smul D.host.E a d, map_smul, hd]
      rw [hφa] at hBa
      show algebraMap (𝓞 D.host.E) D.host.E (a * e * ((T : ℕ) : 𝓞 D.host.E)) =
        algebraMap (𝓞 D.host.E) D.host.E (B (a • d) had - a)
      rw [map_sub, hBa, map_mul, map_mul, map_natCast]
      simp only [hw₀, map_add, map_smul, smul_eq_mul, hx₀z', ← he]
      field_simp
      ring
    have hker : ψ.ker = (Mq wt).toAddSubgroup.addSubgroupOf
        (dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt)).toAddSubgroup := by
      ext ⟨y, hy⟩
      rw [AddMonoidHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton',
        AddSubgroup.mem_addSubgroupOf]
      simp only [Submodule.mem_toAddSubgroup]
      constructor
      · rintro ⟨c, hc⟩
        have hc' : (T : D.host.E) * h x₀ (φ y) = algebraMap (𝓞 D.host.E) D.host.E c * (T : D.host.E) := by
          rw [← hB y hy, ← hc, map_mul, map_natCast]
        have e : y = (y - ((T : D.host.E) * h x₀ (φ y)) • d) + algebraMap (𝓞 D.host.E) D.host.E c • ((T : D.host.E) • d) := by
          rw [smul_smul, ← hc']; abel
        rw [e]
        exact (Mq wt).add_mem (hC y hy).2 (hsmulM _ ⟨c, rfl⟩ _ hTd)
      · intro hyM
        obtain ⟨c, hc⟩ := selfDual_lattice_hermitian_form_integral hx0L0 ((hmem y).1 hyM)
        refine ⟨c, hinjO ?_⟩
        rw [map_mul, hc, hB y hy, map_natCast, mul_comm]
    rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top, mlat_card,
      (GlobalTheory.T.unitaryDatum_levelPrime_split_degree_gram_facts D u).2.2.2.1]
  refine ⟨⟨hLat, hint, hkill, hidx, fun v hv => ?_⟩, x₀, hx₀Lb, hx₀z, d, hdD, hd, fun y hy => ?_⟩
  · exact GlobalTheory.T.hermitian_dual_vector_norm_inv_not_mem_local D.host.F D.host.E D.sp.cm (D.R.N 0) _ (Mq wt) hint d T (D.mem u).A.T_prime.pos hdD hnorm v hv
  · obtain ⟨⟨b, hb⟩, hyM⟩ := hC y hy
    refine ⟨b, ?_⟩
    have : ((b : 𝓞 D.host.E) : D.host.E) = algebraMap (𝓞 D.host.E) D.host.E b := rfl
    rw [this, hb]
    exact hyM
end GlobalTheory.St.G
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.transported_column_lattice_has_level_and_dual_generator : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → TLat (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (D.mem u).A.T D.R.f (Mq wt) ∧ ∃ x₀ ∈ X.Lb, (VS D).hT (X.zu u) x₀ = 1 ∧ ∃ d ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt), Fintype.linearCombination D.host.E (qFr wt) d = x₀ + (((D.mem u).A.T : D.host.E))⁻¹ • X.zu u ∧ ∀ y ∈ dualL (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Mq wt), ∃ a : 𝓞 D.host.E, y - (a : D.host.E) • d ∈ Mq wt := by
  first | exact @GlobalTheory.St.G.mlat_main | exact GlobalTheory.St.G.mlat_main | (intros; apply GlobalTheory.St.G.mlat_main <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.St.G.Stabk
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
variable {X u}
variable {wt} {ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F}
theorem carry (hw : WittX X u wt) (hι : IsAdeleIso X ιA) (h : Hfin X u)
    (Yc : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F))
    (hrep : ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (Yc *ᵥ x))
    (hst : ∀ x ∈ hat D.host.F (Mq wt), Yc *ᵥ x ∈ hat D.host.F (Mq wt))
    (hq : ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈
        OAd D.host.F D.host.E) → (Yc - 1) *ᵥ x ∈ hat D.host.F (Mq wt)) :
    ∀ v ∈ X.B.I.Lf, X.B.I.fmat (h : X.B.I.Gf) *ᵥ v ∈ X.B.I.Lf := by
  obtain ⟨hTL, x₀, hx₀, h1, d, hd, hdx, -⟩ := GlobalTheory.T.transported_column_lattice_has_level_and_dual_generator D X u wt hw
  obtain ⟨hembL, -, -, -, -, -⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hw hι
  intro v hv
  refine mulVec_span X.B.I.Lf
    (Set.range fun x : X.B.I.L => fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) ((x : Fin X.B.I.n → X.B.I.E) i))
    (X.B.I.fmat (h : X.B.I.Gf)) ?_ v hv
  rintro _ ⟨⟨x, hxL⟩, rfl⟩
  have hyL0 : (∑ i, X.ιE (x i) • X.bas i) ∈ (VS D).L0 := (X.L_eq x).1 hxL
  have hcy : X.crd (∑ i, X.ιE (x i) • X.bas i) = x := by
    funext i
    simp [HidaSetting.crd, crdOf, Finsupp.single_apply]
  have hgen : ic X (∑ i, X.ιE (x i) • X.bas i) = fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (x i) := by
    unfold ic incl
    rw [hcy]
  obtain ⟨c, c', s, w, hs, hwM, hyeq⟩ := decomp X u wt hw hx₀ h1 hyL0
  have hA : (Yc - 1) *ᵥ ratA w ∈ hat D.host.F (Mq wt) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact Submodule.sub_mem _ (hst _ (ratA_mem hwM)) (ratA_mem hwM)
  have hB : (Yc - 1) *ᵥ ratA d ∈ hat D.host.F (Mq wt) := hq _ ((dual_iff hTL (ratA d)).1 (ratA_mem hd))
  have hS : Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) s ∈ IntAf X.B.I.F X.B.I.E :=
    Subring.subset_closure (Or.inl ⟨⟨s, hs⟩, rfl⟩)
  have key : X.B.I.fmat (h : X.B.I.Gf) *ᵥ ic X (∑ i, X.ιE (x i) • X.bas i) =
      ic X (∑ i, X.ιE (x i) • X.bas i) +
        Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) s • embA X wt ιA ((Yc - 1) *ᵥ ratA d) +
        embA X wt ιA ((Yc - 1) *ᵥ ratA w) := by
    rw [key1 hι h Yc hrep d x₀ _ hdx, key0 hι h Yc hrep w, hyeq,
      ic_add X (∑ a, c a • X.eX a + ∑ a, c' a • X.fY a + X.ιE s • x₀) (∑ j, w j • qFr wt j),
      ic_add X (∑ a, c a • X.eX a + ∑ a, c' a • X.fY a) (X.ιE s • x₀), ic_smul X (X.ιE s) x₀,
      RingEquiv.symm_apply_apply, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, fix_comb h c c',
      smul_sub]
    abel
  show X.B.I.fmat (h : X.B.I.Gf) *ᵥ (fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (x i)) ∈ X.B.I.Lf
  rw [← hgen, key]
  refine X.B.I.Lf.add_mem (X.B.I.Lf.add_mem ?_ ?_) ((hembL _).1 hA)
  · rw [hgen]
    exact Submodule.subset_span ⟨⟨x, hxL⟩, rfl⟩
  · exact smul_mem_subring X.B.I.Lf hS ((hembL _).1 hB)
end GlobalTheory.St.G.Stabk
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.St.G
open GlobalTheory.St.G.Stabk
theorem stabK_iff : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ((h : X.B.I.Gf) ∈ X.B.I.Kset ↔ ((∀ x, x ∈ hat D.host.F (Mq wt) ↔ y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt)) ∧ ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈ OAd D.host.F D.host.E) → (y.1.1 - 1) *ᵥ x ∈ hat D.host.F (Mq wt))) := by
  intro D X u wt ιA hw hι h y hr
  obtain ⟨hTL, x₀, hx₀, h1, d, hd, hdx, hdual⟩ := GlobalTheory.T.transported_column_lattice_has_level_and_dual_generator D X u wt hw
  obtain ⟨hembL, -, -, -, -, hrepAll⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hw hι
  have hrep := hrepAll h y hr
  obtain ⟨Yi, hYYi, hYiY⟩ : ∃ Yi, y.1.1 * Yi = 1 ∧ Yi * y.1.1 = 1 :=
    ⟨_, Units.mul_inv y.1, Units.inv_mul y.1⟩
  have hK : (h : X.B.I.Gf) ∈ X.B.I.Kset ↔
      ∀ v, v ∈ X.B.I.Lf ↔ X.B.I.fmat (h : X.B.I.Gf) *ᵥ v ∈ X.B.I.Lf := Iff.rfl
  rw [hK]
  constructor
  · intro hKh
    have hS : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt) := by
      intro x
      rw [hembL, hembL, ← hrep]
      exact hKh _
    refine ⟨hS, ?_⟩
    have hx₀L : ic X x₀ ∈ X.B.I.Lf := by
      have hx₀L0 : x₀ ∈ (VS D).L0 := by
        rw [X.Lam_split]
        exact (le_sup_right.trans le_sup_left : X.Lb ≤ _) hx₀
      exact Submodule.subset_span ⟨⟨X.crd x₀, crd_mem_L X hx₀L0⟩, rfl⟩
    have hdq : (y.1.1 - 1) *ᵥ ratA d ∈ hat D.host.F (Mq wt) := by
      rw [hembL, key1 hι h y.1.1 hrep d x₀ _ hdx]
      exact Submodule.sub_mem _ ((hKh _).1 hx₀L) hx₀L
    intro x hx
    have hxd := (dual_iff hTL x).2 hx
    refine span_subring_ind _ _ (fun x => (y.1.1 - 1) *ᵥ x ∈ hat D.host.F (Mq wt)) ?_ ?_ ?_ ?_ x hxd
    · simp
    · intro a b ha hb
      simpa [Matrix.mulVec_add] using Submodule.add_mem _ ha hb
    · intro a ha b hb
      simpa [Matrix.mulVec_smul] using smul_mem_subring _ ha hb
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hdual z hz
      have hAint : Formalism.UG.inclE (F := D.host.F) (Ad D.host.F) (a : D.host.E) ∈ OAd D.host.F D.host.E :=
        Subring.subset_closure (Or.inl ⟨⟨(a : D.host.E), ⟨a, rfl⟩⟩, rfl⟩)
      show (y.1.1 - 1) *ᵥ ratA z ∈ hat D.host.F (Mq wt)
      rw [ratA_split z d (a : D.host.E)]
      exact gen_step _ _ hAint (ratA_mem ha) ((hS _).1 (ratA_mem ha)) hdq
  · rintro ⟨hS, hdq⟩
    have hst : ∀ x ∈ hat D.host.F (Mq wt), y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt) := fun x hx => (hS x).1 hx
    have hst' := inv_stab (hat D.host.F (Mq wt)) y.1.1 Yi hYYi hS
    have hq' : ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D)
        (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈ OAd D.host.F D.host.E) →
        (Yi - 1) *ᵥ x ∈ hat D.host.F (Mq wt) :=
      fun x hx => inv_dq (hat D.host.F (Mq wt)) y.1.1 Yi hYiY hst' (hdq x hx)
    have hinv : X.B.I.fmat ((h⁻¹ : Hfin X u) : X.B.I.Gf) * X.B.I.fmat (h : X.B.I.Gf) = 1 := by
      exact Units.inv_mul _
    have hrep' : ∀ x, X.B.I.fmat ((h⁻¹ : Hfin X u) : X.B.I.Gf) *ᵥ embA X wt ιA x =
        embA X wt ιA (Yi *ᵥ x) := by
      intro x
      have e1 : embA X wt ιA x = X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA (Yi *ᵥ x) := by
        rw [hrep, Matrix.mulVec_mulVec, hYYi, Matrix.one_mulVec]
      rw [e1, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    intro v
    constructor
    · exact carry hw hι h y.1.1 hrep hst hdq v
    · intro hv
      have e2 : v = X.B.I.fmat ((h⁻¹ : Hfin X u) : X.B.I.Gf) *ᵥ (X.B.I.fmat (h : X.B.I.Gf) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      rw [e2]
      exact carry hw hι h⁻¹ Yi hrep' hst' hq' _ hv
end GlobalTheory.St.G
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ((h : X.B.I.Gf) ∈ X.B.I.Kset ↔ ((∀ x, x ∈ hat D.host.F (Mq wt) ↔ y.1.1 *ᵥ x ∈ hat D.host.F (Mq wt)) ∧ ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈ OAd D.host.F D.host.E) → (y.1.1 - 1) *ᵥ x ∈ hat D.host.F (Mq wt))) := by
  first | exact @GlobalTheory.St.G.stabK_iff | exact GlobalTheory.St.G.stabK_iff | (intros; apply GlobalTheory.St.G.stabK_iff <;> assumption)
