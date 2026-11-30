-- Prove2me | solution 1 for GlobalTheory.FlagMahler.mahler_compactness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:12.597493+00:00
-- url     : https://prove2.me/submissions/f2e92969-7067-444f-8eed-9d99031d33e7

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_88.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantNormalForms
import Definitions.hex_1f.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianLatticeMaps
import Definitions.hex_bd.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegralBasisReduction
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Theorems.hex_86.hex_dd.Thm_GlobalTheory_FlagMahler_inv_lact
import Theorems.hex_20.hex_4f.Thm_GlobalTheory_FlagMahler_comp_le_Qy
import Theorems.hex_03.hex_84.Thm_GlobalTheory_FlagMahler_comb_bound
import Theorems.hex_9c.hex_37.Thm_GlobalTheory_FlagMahler_Kset_compact
import Theorems.hex_cf.hex_d7.Thm_GlobalTheory_FlagMahler_Qy_smul_le
import Theorems.hex_55.hex_51.Thm_GlobalTheory_FlagMahler_finite_int_sq
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_4e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_exists_gl
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ea.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralBasisReduction_hermC_normal
import Theorems.hex_4c.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralBasisReduction_reduce
import Theorems.hex_d8.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_exists_normal_frame
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_98.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_emb_cc
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
namespace GlobalTheory.FlagMahler
open ReciprocityTheory.ChartRestriction.G.FD NumberField Module
open Matrix hiding col gram
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
section
open Complex
end
open NumberField Module in
open Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) in
private theorem finite_setOf_reduced_bounded_invariants (C m : ℝ) (hm : 0 < m) :
    {t | ∃ f : Basis (Fin (finrank ℤ X.Λ)) ℤ X.Λ, _root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f = t ∧
      ∃ y, _root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.IsNormal X y ∧ (∀ i, _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y (f i) ≤ C) ∧
        ∀ (v : X.Λ) i, ((f.repr v i : ℤ) : ℝ) ^ 2 ≤ 9 ^ finrank ℤ X.Λ * _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y v / m}.Finite := by
  classical
  have hΨ : ∀ φ : E →+* ℂ, φ ∉ X.Ψ → ComplexEmbedding.conjugate φ ∈ X.Ψ := by
    intro φ hφ
    refine (X.cmType (ComplexEmbedding.conjugate φ)).mpr ?_
    simpa [ComplexEmbedding.conjugate] using hφ
  set B' : ℝ := ∑ τ : X.Ψ, r * |C| / X.c τ with hB'
  have hherm : ∀ y, _root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.IsNormal X y → ∀ u v : Fin r → E, _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y u ≤ C → _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y v ≤ C →
      ∀ φ : E →+* ℂ, ‖φ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm u v)‖ ≤ B' := by
    intro y hy u v hu hv
    have key : ∀ τ : X.Ψ, ‖τ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm u v)‖ ≤ B' := by
      intro τ
      have hc := _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.c_pos X τ
      refine le_trans ?_ (Finset.single_le_sum (f := fun σ : X.Ψ => (r : ℝ) * |C| / X.c σ)
        (fun σ _ => by have := _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.c_pos X σ; positivity) (Finset.mem_univ τ))
      rw [← _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC_emb, _root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.hermC_normal X (hy τ).1 _ (hy τ).2]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (?_ : _ ≤ |C| / X.c τ))).trans ?_
      · have hsn : ‖((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (a : ℕ) : ℝ) : ℂ)‖ = 1 := by
          unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> simp
        rw [norm_mul, norm_mul, Complex.norm_conj, hsn, one_mul]
        have h1 := _root_.GlobalTheory.FlagMahler.comp_le_Qy X y τ u a
        have h2 := _root_.GlobalTheory.FlagMahler.comp_le_Qy X y τ v a
        rw [le_div_iff₀ hc]
        nlinarith [sq_nonneg (‖((y τ)⁻¹ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 u) a‖ - ‖((y τ)⁻¹ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 v) a‖),
          le_abs_self C]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    intro φ
    by_cases hφ : φ ∈ X.Ψ
    · exact key ⟨φ, hφ⟩
    · have := key ⟨_, hΨ φ hφ⟩
      simpa [ComplexEmbedding.conjugate_coe_eq] using this
  have hden : (X.den : E) ≠ 0 := by exact_mod_cast X.den_ne
  set Fz : Set E := {z | IsIntegral ℤ ((X.den : E) * z) ∧ ∀ φ : E →+* ℂ,
    ‖φ ((X.den : E) * z)‖ ≤ (∑ ψ : E →+* ℂ, ‖ψ (X.den : E)‖) * B'} with hFzdef
  have hFz : Fz.Finite :=
    ((Embeddings.finite_of_norm_le E ℂ ((∑ ψ : E →+* ℂ, ‖ψ (X.den : E)‖) * B')).preimage
      (fun a _ b _ h => mul_left_cancel₀ hden h)).subset fun z hz => hz
  refine ((Set.Finite.pi fun i => Set.Finite.pi fun j => hFz).prod
    (Set.Finite.pi fun k => Set.Finite.pi fun i => Set.Finite.pi fun j =>
      _root_.GlobalTheory.FlagMahler.finite_int_sq (9 ^ finrank ℤ X.Λ *
        ((∑ σ : X.Ψ, ‖σ.1 (RingOfIntegers.basis E k : E)‖ ^ 2) * |C|) / m))).subset ?_
  rintro t ⟨f, rfl, y, hy, hfC, hfrep⟩
  refine ⟨?_, ?_⟩
  · simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty, Set.mem_pi, Set.mem_univ, true_implies]
    intro i j
    refine ⟨X.Λ_int _ (f i).2 _ (f j).2, fun φ => ?_⟩
    rw [map_mul, norm_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun ψ : E →+* ℂ => ‖ψ (X.den : E)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)) (hherm y hy _ _ (hfC i) (hfC j) φ)
      (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    intro k i j
    refine (hfrep _ j).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hm.le
    rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.smul_coe]
    exact (_root_.GlobalTheory.FlagMahler.Qy_smul_le X y _ _).trans (mul_le_mul_of_nonneg_left
      ((hfC i).trans (le_abs_self C)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
open NumberField Module in
open Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) in
private theorem gram_eq_transpose_mul_map (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.gram τ G Y = Yᵀ * G.map τ * Y.map (starRingEnd ℂ) := by
  ext a b
  simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.gram, _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC, _root_.ReciprocityTheory.ChartRestriction.G.FD.col, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
open NumberField Module in
open Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) in
private theorem kset_subset_dom (R : ℝ) :
    _root_.GlobalTheory.FlagMahler.Kset X R ⊆ X.dom := by
  intro w hw
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.dom _root_.ReciprocityTheory.ChartRestriction.G.FD.GG
  intro τ
  have hg := (hw τ).1
  have hs : ∀ a : ℕ, _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 a ≠ 0 := by
    intro a; unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> norm_num
  refine ⟨?_, fun i => ?_⟩
  · intro h0
    have := congrArg Matrix.det hg
    rw [gram_eq_transpose_mul_map, det_mul, det_mul, det_transpose, h0, zero_mul, zero_mul,
      det_diagonal] at this
    exact (Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast hs a) this.symm
  · unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.dmin _root_.ReciprocityTheory.ChartRestriction.G.FD.lminor _root_.ReciprocityTheory.ChartRestriction.G.FD.psgn
    rw [hg, submatrix_diagonal _ _ (Fin.castLE_injective _), det_diagonal, Finset.prod_range]
    simp only [Function.comp_apply, Fin.coe_castLE]
    rw [← Complex.ofReal_prod, Complex.ofReal_re, ← Finset.prod_mul_distrib]
    exact Finset.prod_pos fun a _ => mul_self_pos.mpr (hs _)
open NumberField Module in
open Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) in
private theorem gram_map_mul_of_isUStab {γ : GL (Fin r) E} (hγ : _root_.ReciprocityTheory.ChartRestriction.G.FD.IsUStab X.Gm X.Λ γ)
    (τ : E →+* ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.gram τ X.Gm ((γ : Matrix (Fin r) (Fin r) E).map τ * Y) = _root_.ReciprocityTheory.ChartRestriction.G.FD.gram τ X.Gm Y := by
  have hG : (γ : Matrix (Fin r) (Fin r) E)ᵀ * X.Gm * (γ : Matrix (Fin r) (Fin r) E).map _root_.ReciprocityTheory.ChartRestriction.G.FD.cc =
      X.Gm := by
    ext a b
    have := hγ.1 (Pi.single a 1) (Pi.single b 1)
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.herm at this
    simp [mulVec_single, Pi.single_apply, apply_ite _root_.ReciprocityTheory.ChartRestriction.G.FD.cc, _root_.ReciprocityTheory.ChartRestriction.G.FD.cc_one, _root_.ReciprocityTheory.ChartRestriction.G.FD.cc_zero] at this
    rw [← this]
    simp only [Matrix.mul_apply, transpose_apply, map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hc : ((γ : Matrix (Fin r) (Fin r) E).map τ).map (starRingEnd ℂ) =
      ((γ : Matrix (Fin r) (Fin r) E).map _root_.ReciprocityTheory.ChartRestriction.G.FD.cc).map τ := by
    ext a b
    simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.emb_cc]
  rw [gram_eq_transpose_mul_map, gram_eq_transpose_mul_map, Matrix.map_mul, hc, transpose_mul]
  calc Yᵀ * ((γ : Matrix (Fin r) (Fin r) E).map τ)ᵀ * X.Gm.map τ *
        (((γ : Matrix (Fin r) (Fin r) E).map _root_.ReciprocityTheory.ChartRestriction.G.FD.cc).map τ * Y.map (starRingEnd ℂ))
      = Yᵀ * (((γ : Matrix (Fin r) (Fin r) E)ᵀ * X.Gm *
          (γ : Matrix (Fin r) (Fin r) E).map _root_.ReciprocityTheory.ChartRestriction.G.FD.cc).map τ) * Y.map (starRingEnd ℂ) := by
        rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hG]
open NumberField Module in
open Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) in
private theorem norm_entry_le_of_gram_eq_diagonal_sgn (τ : X.Ψ) (W : Matrix (Fin r) (Fin r) ℂ)
    (hW : _root_.ReciprocityTheory.ChartRestriction.G.FD.gram τ.1 X.Gm W = diagonal (fun a : Fin r => ((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (a : ℕ) : ℝ) : ℂ)))
    (l c : Fin r) :
    ‖W l c‖ ≤ ∑ k, ‖(X.Gm.map τ.1)⁻¹ k l‖ * ‖(W⁻¹ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (Pi.single k 1)) c‖ := by
  have hG : IsUnit (X.Gm.map τ.1).det := by
    rw [show (X.Gm.map τ.1).det = τ.1 X.Gm.det from (RingHom.map_det τ.1 X.Gm).symm]
    exact ((map_ne_zero τ.1).mpr X.Gm_det).isUnit
  have hs : ∀ a : ℕ, _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 a ≠ 0 := by
    intro a; unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> norm_num
  have hWd : IsUnit W.det := by
    refine (Ne.isUnit fun h0 => ?_)
    have := congrArg Matrix.det hW
    rw [gram_eq_transpose_mul_map, det_mul, det_mul, det_transpose, h0, zero_mul, zero_mul,
      det_diagonal] at this
    exact (Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast hs a) this.symm
  have hM : (Wᴴ * (X.Gm.map τ.1)ᵀ) * W =
      diagonal (fun a : Fin r => ((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (a : ℕ) : ℝ) : ℂ)) := by
    have := congrArg transpose hW
    rw [gram_eq_transpose_mul_map, transpose_mul, transpose_mul, transpose_transpose,
      diagonal_transpose] at this
    rw [Matrix.mul_assoc]
    exact this
  have hMu : IsUnit (Wᴴ * (X.Gm.map τ.1)ᵀ).det := by
    rw [det_mul, det_conjTranspose, det_transpose]
    exact hWd.star.mul hG
  have hWeq : W l c = (((X.Gm.map τ.1)⁻¹)ᵀ * (W⁻¹)ᴴ *
      diagonal (fun a : Fin r => ((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (a : ℕ) : ℝ) : ℂ))) l c := by
    have h1 : W = (Wᴴ * (X.Gm.map τ.1)ᵀ)⁻¹ *
        diagonal (fun a : Fin r => ((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (a : ℕ) : ℝ) : ℂ)) := by
      rw [← hM, Matrix.nonsing_inv_mul_cancel_left _ _ hMu]
    nth_rewrite 1 [h1]
    simp only [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv]
  have hr : ∀ k, (W⁻¹ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (Pi.single k 1)) c = W⁻¹ c k := by
    intro k
    have : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (Pi.single k (1 : E)) = Pi.single k 1 := by
      ext a
      simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb, Pi.single_apply, apply_ite τ.1]
    rw [this]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [hr]
  have hsn : ‖((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (c : ℕ) : ℝ) : ℂ)‖ = 1 := by
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> simp
  rw [hWeq, mul_diagonal, Matrix.mul_apply, norm_mul, hsn, mul_one]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, transpose_apply, conjTranspose_apply, norm_star]
end GlobalTheory.FlagMahler
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagMahler
open ReciprocityTheory.ChartRestriction.G.FD NumberField Module
open Matrix hiding col gram
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
open NumberField Module
open Matrix
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r)
namespace GlobalTheory.FlagMahler
namespace _root_.GlobalTheory.FlagMahler
theorem _root_.solution : _root_.ReciprocityTheory.ChartRestriction.G.FD.MahlerCompactnessCriterion (E := E) := by
  classical
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.MahlerCompactnessCriterion
  intro r X ε hε
  obtain ⟨S, hS⟩ := X.Γ_index
  set n := finrank ℤ X.Λ with hn
  have hm : 0 < ε ^ 2 := by positivity
  set C : ℝ := 2 ^ (n * (n - 1)) * |(_root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Bm X (_root_.ReciprocityTheory.ChartRestriction.G.FD.RealPlaceEmbeddings.zb X)).det| / (ε ^ 2) ^ (n - 1) with hC
  set T := {t | ∃ f : Basis (Fin n) ℤ X.Λ, _root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f = t ∧
      ∃ y, _root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.IsNormal X y ∧ (∀ i, _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y (f i) ≤ C) ∧
        ∀ (v : X.Λ) i, ((f.repr v i : ℤ) : ℝ) ^ 2 ≤ 9 ^ n * _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y v / ε ^ 2} with hTdef
  have hT : T.Finite := finite_setOf_reduced_bounded_invariants X C (ε ^ 2) hm
  let g : _ → Basis (Fin n) ℤ X.Λ := fun t => if h : t ∈ T then Classical.choose h else _root_.ReciprocityTheory.ChartRestriction.G.FD.RealPlaceEmbeddings.zb X
  have hg : ∀ t ∈ T, _root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X (g t) = t := by
    intro t ht
    simp only [g, dif_pos ht]
    exact (Classical.choose_spec ht).1
  set R : ℝ := ∑ t ∈ hT.toFinset, ∑ s ∈ S, |_root_.GlobalTheory.FlagMahler.bound X C (g t) s| with hR
  refine ⟨_root_.GlobalTheory.FlagMahler.Kset X R, _root_.GlobalTheory.FlagMahler.Kset_compact X R,
    kset_subset_dom X R, ?_⟩
  intro x hx hla
  obtain ⟨b, hb, hnorm⟩ := _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantNormalForms.exists_normal_frame X hx
  set y : X.Ψ → Matrix (Fin r) (Fin r) ℂ := fun τ => _root_.ReciprocityTheory.ChartRestriction.G.FD.mat (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) τ with hy
  have hxdom := hx
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.dom _root_.ReciprocityTheory.ChartRestriction.G.FD.GG at hxdom
  have hbor := hb
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor at hbor
  have hynorm : _root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.IsNormal X y := by
    intro τ
    refine ⟨?_, (hnorm τ).1⟩
    show (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat b τ).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hxdom τ).1 (hbor τ).1
  have hQy : ∀ v : Fin r → E,
      _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y v = ∑ τ, X.c τ * X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 v) := by
    intro v
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [(hnorm τ).2]
  have hsq : ε ^ 2 ≤ X.firstMinimumSq x := by
    have h1 : ε ≤ √(X.firstMinimumSq x) := hla
    exact (Real.le_sqrt' hε).mp h1
  have hmin : ∀ v ∈ X.Λ, v ≠ 0 → ε ^ 2 ≤ _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.Qy X y v := by
    intro v hv hv0
    refine hsq.trans ?_
    rw [hQy]
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.firstMinimumSq
    refine csInf_le ⟨0, ?_⟩ ⟨v, hv, hv0, rfl⟩
    rintro t ⟨w, -, hw0, rfl⟩
    exact Finset.sum_nonneg fun τ _ =>
      mul_nonneg (_root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.c_pos X τ).le (X.maj_pos hx τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.emb_ne_zero τ.1 hw0)).le
  obtain ⟨f, hfC, hfrep⟩ := _root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.reduce X hynorm hm hmin
  have htT : _root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f ∈ T := ⟨f, rfl, y, hynorm, hfC, hfrep⟩
  obtain ⟨γ, hγU, -, hγinv⟩ := _root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.exists_gl X (f := f) (f' := g (_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f)) (hg _ htT).symm
  obtain ⟨s, hsS, hsΓ⟩ := hS γ hγU
  refine ⟨s⁻¹ * γ, hsΓ, b, hb, ?_⟩
  intro τ
  have hW : _root_.ReciprocityTheory.ChartRestriction.G.FD.mat (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact (s⁻¹ * γ) (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b)) τ =
      ((s⁻¹ * γ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * y τ := rfl
  have hgram : _root_.ReciprocityTheory.ChartRestriction.G.FD.gram τ.1 X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact (s⁻¹ * γ) (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b)) τ) =
      diagonal (fun a : Fin r => ((_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 (a : ℕ) : ℝ) : ℂ)) := by
    rw [hW, gram_map_mul_of_isUStab X (X.Γ_stab _ hsΓ)]
    exact (hnorm τ).1
  refine ⟨hgram, fun l c => ?_⟩
  have hcoord : ∀ k, ‖((_root_.ReciprocityTheory.ChartRestriction.G.FD.mat (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact (s⁻¹ * γ) (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b)) τ)⁻¹ *ᵥ
      _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (Pi.single k 1)) c‖ ≤
      ∑ i, ‖(((_root_.ReciprocityTheory.ChartRestriction.G.FD.RealPlaceEmbeddings.qb X (g (_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f))).repr
        ((s : Matrix (Fin r) (Fin r) E) *ᵥ Pi.single k 1) i : ℚ) : ℂ)‖ * (1 + |C| / X.c τ) := by
    intro k
    rw [hW, _root_.GlobalTheory.FlagMahler.inv_lact, _root_.mul_inv_rev, inv_inv, Units.val_mul,
      ← Matrix.mulVec_mulVec, hγinv]
    refine (_root_.GlobalTheory.FlagMahler.comb_bound X y τ _ (fun i => (f i : Fin r → E)) c).trans ?_
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.c_pos X τ
    gcongr
    exact (hfC i).trans (le_abs_self C)
  have hentry := norm_entry_le_of_gram_eq_diagonal_sgn X τ _ hgram l c
  show ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.mat (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact (s⁻¹ * γ) (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b)) τ l c‖ ≤ R
  refine hentry.trans ?_
  have hQ : ∀ (σ : X.Ψ) (k : Fin r), 0 ≤ ∑ i, ‖(((_root_.ReciprocityTheory.ChartRestriction.G.FD.RealPlaceEmbeddings.qb X (g (_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f))).repr
      ((s : Matrix (Fin r) (Fin r) E) *ᵥ Pi.single k 1) i : ℚ) : ℂ)‖ * (1 + |C| / X.c σ) :=
    fun σ k => Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (by have := _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticLatticeForms.c_pos X σ; positivity)
  refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcoord k) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (le_trans (le_abs_self (_root_.GlobalTheory.FlagMahler.bound X C (g (_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f)) s)) ?_)
  · unfold _root_.GlobalTheory.FlagMahler.bound
    refine le_trans ?_ (Finset.single_le_sum (fun σ _ => Finset.sum_nonneg fun l' _ =>
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (hQ σ k)) (Finset.mem_univ τ))
    exact Finset.single_le_sum (f := fun l' : Fin r => ∑ k : Fin r, ‖(X.Gm.map τ.1)⁻¹ k l'‖ *
      ∑ i, ‖(((_root_.ReciprocityTheory.ChartRestriction.G.FD.RealPlaceEmbeddings.qb X (g (_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f))).repr
        ((s : Matrix (Fin r) (Fin r) E) *ᵥ Pi.single k 1) i : ℚ) : ℂ)‖ * (1 + |C| / X.c τ))
      (fun l' _ => Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (hQ τ k))
      (Finset.mem_univ l)
  · rw [hR]
    have ht : _root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f ∈ hT.toFinset := hT.mem_toFinset.mpr htT
    refine le_trans ?_ (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun s' _ =>
      abs_nonneg (_root_.GlobalTheory.FlagMahler.bound X C (g t) s')) ht)
    exact Finset.single_le_sum
      (f := fun s' => |_root_.GlobalTheory.FlagMahler.bound X C (g (_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianLatticeMaps.ty X f)) s'|)
      (fun _ _ => abs_nonneg _) hsS
end _root_.GlobalTheory.FlagMahler
end GlobalTheory.FlagMahler
