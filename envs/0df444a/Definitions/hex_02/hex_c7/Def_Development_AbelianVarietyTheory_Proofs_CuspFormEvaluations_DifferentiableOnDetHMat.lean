-- Prove2me | Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:39:05.653647+00:00
-- url     : https://prove2.me/theorems/02c711e5-f73b-5827-b4b7-0387c4fe4e18
-- title:
--   Differentiable On Det HMat
-- statement:
--   Definitions and structural lemmas for Differentiable On Det HMat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/DifferentiableOnDetHMat.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PerMove_bor_diag_ne
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_PerMove_bor_inv_diag
import Theorems.hex_71.hex_bd.Thm_GlobalTheory_PerMove_bor_inv_tri
import Theorems.hex_38.hex_5f.Thm_GlobalTheory_PerMove_bor_tri
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_PerMove_det_of_triangular
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_PerMove_hermC_col_mul
import Theorems.hex_59.hex_8a.Thm_GlobalTheory_PerMove_map_cc
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_RiemannRel_det_ne_zero
import Theorems.hex_e8.hex_1d.Thm_GlobalTheory_RiemannRel_hermForm_col
import Theorems.hex_d6.hex_a7.Thm_GlobalTheory_RiemannRel_symm_posDef
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_ThFr_Gauss_isSympl_bas
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_d9.hex_d2.Thm_GlobalTheory_ThFr_imInv_eq
import Theorems.hex_b0.hex_4c.Thm_GlobalTheory_ThFr_im_neg_half_pos
import Theorems.hex_d9.hex_fd.Thm_GlobalTheory_ThFr_perMat_mulVec_single
import Theorems.hex_f5.hex_64.Thm_GlobalTheory_UnitFrame_im_sum_periods
import Theorems.hex_c1.hex_35.Thm_GlobalTheory_UnitFrame_trace_eq_sum_re
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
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
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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


set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
open Classical in

def borMat (b : Frame X.Ψ r) : Matrix (X.Ψ × Fin r) (X.Ψ × Fin r) ℂ :=
  Matrix.of fun p q => if q.1 = p.1 then
    (if (p.2 : ℕ) < X.p0 then (mat b p.1)ᵀ p.2 q.2 else (mat b p.1)⁻¹ p.2 q.2) else 0
theorem borMat_of_lt (b : Frame X.Ψ r) (τ : X.Ψ) {a : Fin r} (h : (a : ℕ) < X.p0) (c : Fin r) :
    borMat X b (τ, a) (τ, c) = b τ c a := by
  simp [borMat, h, mat]
theorem borMat_of_le (b : Frame X.Ψ r) (τ : X.Ψ) {a : Fin r} (h : X.p0 ≤ (a : ℕ)) (c : Fin r) :
    borMat X b (τ, a) (τ, c) = (mat b τ)⁻¹ a c := by
  simp [borMat, not_lt.2 h]
theorem borMat_of_ne (b : Frame X.Ψ r) {p q : X.Ψ × Fin r} (h : q.1 ≠ p.1) :
    borMat X b p q = 0 := by
  simp [borMat, h]
variable {X}
theorem borMat_eq_zero_of_lt {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) {p q : X.Ψ × Fin r}
    (h : (p.2 : ℕ) < X.p0) (hq : p.2 < q.2) : borMat X b p q = 0 := by
  simp only [borMat, of_apply, if_pos h, transpose_apply]
  split_ifs
  · exact PerMove.bor_tri hb _ hq
  · rfl
theorem borMat_eq_zero_of_le {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) {p q : X.Ψ × Fin r}
    (h : X.p0 ≤ (p.2 : ℕ)) (hq : q.2 < p.2) : borMat X b p q = 0 := by
  simp only [borMat, of_apply, if_neg (not_lt.2 h)]
  split_ifs
  · exact PerMove.bor_inv_tri hb _ hq
  · rfl
theorem borMat_diag {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (p : X.Ψ × Fin r) :
    borMat X b p p = rowFac X (fun τ a => b τ a a) p := by
  simp only [borMat, of_apply, if_true, rowFac]
  split_ifs
  · rfl
  · exact PerMove.bor_inv_diag hb _ _
theorem det_borMat {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (idx : Fin g ≃ X.Ψ × Fin r) :
    ((borMat X b).submatrix idx idx).det = ∏ p, rowFac X (fun τ a => b τ a a) p := by
  let w : Fin r → ℤ := fun a => if (a : ℕ) < X.p0 then -(a : ℕ) - 1 else (a : ℕ)
  have hw : Function.Injective w := by
    intro a c h
    simp only [w] at h
    ext
    split_ifs at h <;> omega
  rw [PerMove.det_of_triangular
    (fun k => toLex (Fintype.equivFin X.Ψ (idx k).1, w (idx k).2)) ?_ _ fun k l hkl => ?_]
  · rw [← idx.prod_comp]
    exact Finset.prod_congr rfl fun k _ => borMat_diag hb _
  · intro k l h
    have h' := toLex.injective h
    rw [Prod.mk.injEq] at h'
    exact idx.injective (Prod.ext ((Fintype.equivFin X.Ψ).injective h'.1) (hw h'.2))
  · rw [submatrix_apply]
    by_cases hτ : (idx l).1 = (idx k).1
    · simp only [hτ, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or, w] at hkl
      rcases lt_or_ge ((idx k).2 : ℕ) X.p0 with hk | hk
      · refine borMat_eq_zero_of_lt hb hk ?_
        rw [Fin.lt_def]
        split_ifs at hkl <;> omega
      · refine borMat_eq_zero_of_le hb hk ?_
        rw [Fin.lt_def]
        split_ifs at hkl <;> omega
    · exact borMat_of_ne X b hτ
theorem det_borMat_ne_zero {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (idx : Fin g ≃ X.Ψ × Fin r) :
    ((borMat X b).submatrix idx idx).det ≠ 0 := by
  rw [det_borMat hb]
  exact Finset.prod_ne_zero_iff.2 fun p _ =>
    rowFac_ne_zero (fun τ a => PerMove.bor_diag_ne hb τ a) p
theorem per_rmul (x : Frame X.Ψ r) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (v : Fin r → E) :
    per X (rmul x b) v = borMat X b *ᵥ per X x v := by
  funext ⟨τ, a⟩
  have hm : mat (rmul x b) τ = mat x τ * mat b τ := rfl
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single τ]
  · rcases lt_or_ge (a : ℕ) X.p0 with ha | ha
    · rw [per_of_lt X _ _ _ ha, hm, PerMove.hermC_col_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [borMat_of_lt X b τ ha]
      rcases lt_or_ge (c : ℕ) X.p0 with hc | hc
      · rw [per_of_lt X _ _ _ hc]; rfl
      · rw [PerMove.bor_tri hb τ (show a < c by rw [Fin.lt_def]; omega),
          (hb τ).2 c a (by rw [Fin.lt_def]; omega), zero_mul, zero_mul]
    · rw [per_of_le X _ _ _ ha, hm, Matrix.mul_inv_rev, ← mulVec_mulVec, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [borMat_of_le X b τ ha]
      rcases lt_or_ge (c : ℕ) X.p0 with hc | hc
      · rw [PerMove.bor_inv_tri hb τ (show c < a by rw [Fin.lt_def]; omega), zero_mul, zero_mul]
      · rw [per_of_le X _ _ _ hc]
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun c _ => by rw [borMat_of_ne X b hσ, zero_mul]
  · simp
theorem per_rmul_idx (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r) {b : Frame X.Ψ r}
    (hb : b ∈ Bor X.Ψ r) (v : Fin r → E) :
    per X (rmul x b) v ∘ idx = (borMat X b).submatrix idx idx *ᵥ (per X x v ∘ idx) := by
  rw [per_rmul x hb, submatrix_mulVec_equiv]
  congr 2
  funext p; simp
variable (X) in

def Hm (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r) :
    Matrix (Fin g) (Fin g) ℂ :=
  (hMat X bas idx x)ᵀ * imInv X bas idx x * (hMat X bas idx x).map conj
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
section Rmul
variable (x : Frame X.Ψ r) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
include hb
theorem perMat_rmul (s : Fin g → Fin g ⊕ Fin g) :
    perMat X bas idx s (rmul x b) = (borMat X b).submatrix idx idx * perMat X bas idx s x := by
  ext i k
  exact congrFun (per_rmul_idx idx x hb (bas (Pi.single (s k) 1))) i
theorem hMat_rmul :
    hMat X bas idx (rmul x b) = hMat X bas idx x * ((borMat X b).submatrix idx idx)⁻¹ := by
  rw [hMat, perMat_rmul bas idx x hb, Matrix.mul_inv_rev, hMat]
theorem hMat_rmul_mul :
    hMat X bas idx (rmul x b) * (borMat X b).submatrix idx idx = hMat X bas idx x := by
  rw [hMat_rmul bas idx x hb, nonsing_inv_mul_cancel_right _ _ (det_borMat_ne_zero hb idx).isUnit]
theorem tauMat_rmul : tauMat X bas idx (rmul x b) = tauMat X bas idx x := by
  rw [tauMat, perMat_rmul bas idx x hb, ← Matrix.mul_assoc, hMat_rmul_mul bas idx x hb, tauMat]
end Rmul
variable (X) in

theorem c_pos (τ : X.Ψ) : 0 < X.c τ :=
  mul_pos two_pos (norm_pos_iff.2 ((map_ne_zero τ.1).2 X.ξ0_ne))
variable (X) in

theorem emb_neg_half (τ : X.Ψ) : τ.1 (-(X.κ0 / 2)) = I * (X.c τ / 2 : ℝ) := by
  have hξ : (τ.1 X.ξ0).re = 0 := by
    have h := congrArg Complex.re (PerMove.map_cc τ.1 X.ξ0)
    rw [X.ξ0_im, map_neg, neg_re, conj_re] at h
    linarith
  have hpos := im_neg_half_pos X τ
  have hn : |(τ.1 X.ξ0).im| = ‖τ.1 X.ξ0‖ := Complex.abs_im_eq_norm.mpr hξ
  have key : τ.1 (-(X.κ0 / 2)) = -τ.1 X.ξ0 ∨ τ.1 (-(X.κ0 / 2)) = τ.1 X.ξ0 := by
    rcases X.κ0_xi with h | h
    · left; rw [← map_neg, h]; congr 1; ring
    · right; rw [h]; congr 1; ring
  apply Complex.ext
  · rcases key with h | h <;> simp [h, hξ]
  · simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul, zero_add, Data.c, ← hn]
    rcases key with h | h <;> rw [h] at hpos ⊢
    · rw [neg_im] at hpos ⊢
      rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos hpos]; ring
variable (X) in

theorem EF_eq_sum (u v : Fin r → E) : (EF X u v : ℝ) =
    ∑ τ : X.Ψ, X.c τ * -(hermC τ.1 X.Gm (Data.emb τ.1 u) (Data.emb τ.1 v)).im := by
  rw [EF_def, UnitFrame.trace_eq_sum_re X.Ψ X.cmType]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, emb_neg_half, ← hermC_emb]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring
theorem hermForm_diagonal_c (z w : X.Ψ × Fin r → ℂ) :
    hermForm (Matrix.diagonal fun i => (X.c (idx i).1 : ℂ)) (z ∘ idx) (w ∘ idx) =
      ∑ τ, (X.c τ : ℂ) * ∑ a, z (τ, a) * conj (w (τ, a)) := by
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun τ a => (X.c τ : ℂ) * (z (τ, a) * conj (w (τ, a)))), hermForm,
    dotProduct]
  refine Fintype.sum_equiv idx _ _ fun k => ?_
  rw [mulVec_diagonal]
  simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def]
  ring
theorem im_hermForm_diagonal_c {x : Frame X.Ψ r} (ho : X.IsOrtho x) (u v : Fin r → E) :
    (hermForm (Matrix.diagonal fun i => (X.c (idx i).1 : ℂ)) (per X x u ∘ idx)
      (per X x v ∘ idx)).im = EF X u v := by
  rw [hermForm_diagonal_c, EF_eq_sum, im_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [im_ofReal_mul, ← UnitFrame.im_sum_periods X.p0 τ.1 X.Gm (mat x τ) (ho τ)]
  rfl
theorem gram_mul_im (G A τ : Matrix (Fin g) (Fin g) ℂ)
    (hM : ∀ j k, ((Aᵀ * G * A.map conj) j k).im = 0)
    (hN : ∀ j k, ((Aᵀ * G * (A * τ).map conj) j k).im = -(1 : Matrix (Fin g) (Fin g) ℝ) j k) :
    Aᵀ * G * A.map conj * τ.map (fun z => (z.im : ℂ)) = 1 := by
  rw [Matrix.map_mul, ← Matrix.mul_assoc] at hN
  generalize Aᵀ * G * A.map conj = M at hM hN
  ext j k
  have h := hN j k
  simp only [mul_apply, im_sum, map_apply, mul_im, hM, conj_im, zero_mul, add_zero, mul_neg,
    Finset.sum_neg_distrib, neg_inj] at h
  apply Complex.ext
  · simp only [mul_apply, re_sum, map_apply, re_mul_ofReal, h]
    by_cases hjk : j = k <;> simp [one_apply, hjk]
  · simp only [mul_apply, im_sum, map_apply, im_mul_ofReal, hM]
    by_cases hjk : j = k <;> simp [one_apply, hjk]
variable {bas}
theorem riemann_of_isOrtho (hs : IsSympl X bas) {x : Frame X.Ψ r} (ho : X.IsOrtho x) :
    IsUnit (perMat X bas idx Sum.inl x).det ∧ (tauMat X bas idx x).IsSymm ∧
      ((tauMat X bas idx x).map Complex.im).PosDef ∧
      Hm X bas idx x = Matrix.diagonal fun i => (X.c (idx i).1 : ℂ) := by
  set G : Matrix (Fin g) (Fin g) ℂ := Matrix.diagonal fun i => (X.c (idx i).1 : ℂ) with hG
  set A := perMat X bas idx Sum.inl x with hA
  set B := perMat X bas idx Sum.inr x with hB
  have hE (s t : Fin g → Fin g ⊕ Fin g) (j k : Fin g) :
      (((perMat X bas idx s x)ᵀ * G * (perMat X bas idx t x).map conj) j k).im =
        -(omegaStd (Pi.single (s j) 1) (Pi.single (t k) 1) : ℤ) := by
    rw [← RiemannRel.hermForm_col, perMat_mulVec_single, perMat_mulVec_single, hG,
      im_hermForm_diagonal_c idx ho, hs]
    push_cast
    rfl
  have hM : ∀ j k, ((Aᵀ * G * A.map conj) j k).im = 0 := fun j k => by
    rw [hE]; simp [omegaStd]
  have hN : ∀ j k, ((Aᵀ * G * B.map conj) j k).im = -(1 : Matrix (Fin g) (Fin g) ℝ) j k := by
    intro j k
    rw [hE]
    by_cases h : j = k
    · subst h
      simp [omegaStd, Pi.single_apply]
    · simp [omegaStd, Pi.single_apply, h, Ne.symm h]
  have hK : ∀ j k, ((Bᵀ * G * B.map conj) j k).im = 0 := fun j k => by
    rw [hE]; simp [omegaStd]
  have hH : G.IsHermitian := by
    rw [hG, Matrix.isHermitian_diagonal_iff]
    intro a; exact Complex.conj_ofReal _
  have hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm G z z).re := by
    intro z hz
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
    have h : (hermForm G z z).re = ∑ i, X.c (idx i).1 * normSq (z i) := by
      rw [hermForm, dotProduct, re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hG, mulVec_diagonal, mul_left_comm, Pi.star_apply, RCLike.star_def, mul_conj,
        ← ofReal_mul, ofReal_re]
    rw [h]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (c_pos X _).le (normSq_nonneg _))
      ⟨k, Finset.mem_univ _, mul_pos (c_pos X _) (normSq_pos.2 hk)⟩
  have hdet := RiemannRel.det_ne_zero G A B hpos hM hN
  have hu : IsUnit A.det := hdet.isUnit
  have hAB : A * tauMat X bas idx x = B := mul_nonsing_inv_cancel_left _ _ hu
  have h := RiemannRel.symm_posDef G A _ hH hdet hpos hM (by rw [hAB]; exact hN)
    (by rw [hAB]; exact hK)
  refine ⟨hu, h.1, h.2, ?_⟩
  have h1 : A * hMat X bas idx x = 1 := mul_nonsing_inv _ hu
  rw [Hm, imInv_eq, inv_eq_left_inv (gram_mul_im G A _ hM (by rw [hAB]; exact hN))]
  calc _ = (A * hMat X bas idx x)ᵀ * G * (A * hMat X bas idx x).map conj := by
        rw [transpose_mul, Matrix.map_mul]; simp only [Matrix.mul_assoc]
    _ = G := by rw [h1]; simp
section Dom
variable (hs : IsSympl X bas) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
include hs hx
theorem tauMat_isSymm : (tauMat X bas idx x).IsSymm :=
  tauMat_rmul bas idx x (FrameDegreeData.bOf_mem X hx) ▸
    (riemann_of_isOrtho idx hs (FrameDegreeData.ortho_bOf X hx)).2.1
end Dom
example : (tauMat HyperbolicCusp.flagData Gauss.bas Gauss.idx Gauss.one).IsSymm :=
  tauMat_isSymm _ Gauss.isSympl_bas Gauss.one_mem
end
end GlobalTheory.ThFr


