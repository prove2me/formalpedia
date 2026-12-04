-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.Nset_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:21.887057+00:00
-- url     : https://prove2.me/submissions/b4242fc7-485c-4a6c-8bc8-b107497175ae

import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
private theorem gram_eq_transpose_mul_map_mul' (σ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    ReciprocityTheory.ChartRestriction.G.FD.gram σ G M = Mᵀ * G.map σ * M.map (starRingEnd ℂ) := by
  ext a c
  simp only [ReciprocityTheory.ChartRestriction.G.FD.gram, ReciprocityTheory.ChartRestriction.G.FD.hermC, ReciprocityTheory.ChartRestriction.G.FD.col,
    Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
private theorem submatrix_castLE_mul_of_left_zero {i : ℕ} (h : i ≤ r) (M N : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ (a : Fin i) (k : Fin r), i ≤ (k : ℕ) → M (Fin.castLE h a) k = 0) :
    (M * N).submatrix (Fin.castLE h) (Fin.castLE h) =
      M.submatrix (Fin.castLE h) (Fin.castLE h) * N.submatrix (Fin.castLE h) (Fin.castLE h) := by
  ext a c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  calc ∑ x : Fin i, M (Fin.castLE h a) (Fin.castLE h x) * N (Fin.castLE h x) (Fin.castLE h c)
      = ∑ k ∈ Finset.univ.map (Fin.castLEEmb h), M (Fin.castLE h a) k * N k (Fin.castLE h c) := by
        simp [Finset.sum_map]
    _ = ∑ k, M (Fin.castLE h a) k * N k (Fin.castLE h c) := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
        have hik : i ≤ (k : ℕ) := by
          by_contra hlt
          push_neg at hlt
          exact hk (Finset.mem_map.2 ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hM a k hik, zero_mul]
private theorem submatrix_castLE_mul_of_right_zero {i : ℕ} (h : i ≤ r) (N U : Matrix (Fin r) (Fin r) ℂ)
    (hU : ∀ (k : Fin r) (c : Fin i), i ≤ (k : ℕ) → U k (Fin.castLE h c) = 0) :
    (N * U).submatrix (Fin.castLE h) (Fin.castLE h) =
      N.submatrix (Fin.castLE h) (Fin.castLE h) * U.submatrix (Fin.castLE h) (Fin.castLE h) := by
  ext a c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  calc ∑ x : Fin i, N (Fin.castLE h a) (Fin.castLE h x) * U (Fin.castLE h x) (Fin.castLE h c)
      = ∑ k ∈ Finset.univ.map (Fin.castLEEmb h), N (Fin.castLE h a) k * U k (Fin.castLE h c) := by
        simp [Finset.sum_map]
    _ = ∑ k, N (Fin.castLE h a) k * U k (Fin.castLE h c) := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
        have hik : i ≤ (k : ℕ) := by
          by_contra hlt
          push_neg at hlt
          exact hk (Finset.mem_map.2 ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hU k c hik, mul_zero]
private theorem exists_dmin_rmul_eq_normSq_mul (x b : Frame X.Ψ r) (hb : b ∈ Bor X.Ψ r) (τ : X.Ψ)
    (i : Fin (r + 1)) :
    ∃ d : ℂ, d ≠ 0 ∧ dmin X.Gm (rmul x b) τ i = (Complex.normSq d : ℂ) * dmin X.Gm x τ i := by
  have h : (i : ℕ) ≤ r := Nat.le_of_lt_succ i.isLt
  have hB : (mat b τ).BlockTriangular id := by
    intro a c hac
    exact (hb τ).2 a c hac
  refine ⟨((mat b τ).submatrix (Fin.castLE h) (Fin.castLE h)).det, ?_, ?_⟩
  · have hdet := (hb τ).1
    rw [Matrix.det_of_upperTriangular hB] at hdet
    rw [Matrix.det_of_upperTriangular (by intro a c hac; exact hB (show Fin.castLE h c < Fin.castLE h a from hac))]
    exact Finset.prod_ne_zero_iff.2 fun a _ =>
      Finset.prod_ne_zero_iff.1 hdet (Fin.castLE h a) (Finset.mem_univ _)
  · have hL : ∀ (a : Fin (i : ℕ)) (k : Fin r), (i : ℕ) ≤ (k : ℕ) →
        (mat b τ)ᵀ (Fin.castLE h a) k = 0 := by
      intro a k hik
      have ha := a.isLt
      exact hB (show Fin.castLE h a < k by rw [Fin.lt_iff_val_lt_val, Fin.coe_castLE]; omega)
    have hU : ∀ (k : Fin r) (c : Fin (i : ℕ)), (i : ℕ) ≤ (k : ℕ) →
        ((mat b τ).map (starRingEnd ℂ)) k (Fin.castLE h c) = 0 := by
      intro k c hik
      have hc := c.isLt
      have hz : mat b τ k (Fin.castLE h c) = 0 :=
        hB (show Fin.castLE h c < k by rw [Fin.lt_iff_val_lt_val, Fin.coe_castLE]; omega)
      rw [Matrix.map_apply, hz, map_zero]
    unfold dmin lminor
    rw [show mat (rmul x b) τ = mat x τ * mat b τ from rfl, gram_eq_transpose_mul_map_mul', gram_eq_transpose_mul_map_mul',
      Matrix.transpose_mul, Matrix.map_mul]
    have key : (mat b τ)ᵀ * (mat x τ)ᵀ * X.Gm.map (τ : E →+* ℂ) *
        ((mat x τ).map (starRingEnd ℂ) * (mat b τ).map (starRingEnd ℂ)) =
        (mat b τ)ᵀ * ((mat x τ)ᵀ * X.Gm.map (τ : E →+* ℂ) * (mat x τ).map (starRingEnd ℂ)) *
          (mat b τ).map (starRingEnd ℂ) := by
      simp only [Matrix.mul_assoc]
    rw [key, submatrix_castLE_mul_of_right_zero h _ _ hU, submatrix_castLE_mul_of_left_zero h _ _ hL, Matrix.det_mul, Matrix.det_mul]
    have h1 : ((mat b τ)ᵀ).submatrix (Fin.castLE h) (Fin.castLE h) =
        ((mat b τ).submatrix (Fin.castLE h) (Fin.castLE h))ᵀ := rfl
    have h2 : ((mat b τ).map (starRingEnd ℂ)).submatrix (Fin.castLE h) (Fin.castLE h) =
        ((mat b τ).submatrix (Fin.castLE h) (Fin.castLE h)).map (starRingEnd ℂ) := rfl
    have h3 : (((mat b τ).submatrix (Fin.castLE h) (Fin.castLE h)).map (starRingEnd ℂ)).det =
        starRingEnd ℂ ((mat b τ).submatrix (Fin.castLE h) (Fin.castLE h)).det :=
      (RingHom.map_det _ _).symm
    rw [h1, h2, h3, Matrix.det_transpose, ← Complex.mul_conj]
    ring
private theorem rmul_mem_dom' {x b : Frame X.Ψ r} (hx : x ∈ X.dom) (hb : b ∈ Bor X.Ψ r) :
    rmul x b ∈ X.dom := by
  have hx' : x ∈ GG X.Ψ X.Gm X.p0 := hx
  show rmul x b ∈ GG X.Ψ X.Gm X.p0
  simp only [GG, Set.mem_setOf_eq] at hx' ⊢
  intro τ
  refine ⟨?_, fun i => ?_⟩
  · show (mat x τ * mat b τ).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hx' τ).1 (hb τ).1
  · obtain ⟨d, hd, he⟩ := exists_dmin_rmul_eq_normSq_mul X x b hb τ i
    rw [he, Complex.re_ofReal_mul]
    have h0 := (hx' τ).2 i
    have hn : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
    nlinarith
private theorem rmul_assoc_upper_bounds (u v w : Frame X.Ψ r) : rmul (rmul u v) w = rmul u (rmul v w) := by
  funext τ
  show mat u τ * mat v τ * mat w τ = mat u τ * (mat v τ * mat w τ)
  exact Matrix.mul_assoc _ _ _
private theorem rmul_mem_bor_of_mem {u v : Frame X.Ψ r} (hu : u ∈ Bor X.Ψ r) (hv : v ∈ Bor X.Ψ r) :
    rmul u v ∈ Bor X.Ψ r := by
  simp only [Bor, Set.mem_setOf_eq]
  intro τ
  have h1 : (mat u τ).BlockTriangular id := by
    intro a c h
    exact (hu τ).2 a c h
  have h2 : (mat v τ).BlockTriangular id := by
    intro a c h
    exact (hv τ).2 a c h
  refine ⟨?_, fun a c hac => (h1.mul h2) hac⟩
  show (mat u τ * mat v τ).det ≠ 0
  rw [Matrix.det_mul]
  exact mul_ne_zero (hu τ).1 (hv τ).1
private theorem exists_mem_bor_rmul_rmul_eq {u : Frame X.Ψ r} (hu : u ∈ Bor X.Ψ r) :
    ∃ v ∈ Bor X.Ψ r, ∀ y : Frame X.Ψ r, rmul (rmul y u) v = y := by
  refine ⟨fun τ => ((mat u τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ), ?_, fun y => ?_⟩
  · simp only [Bor, Set.mem_setOf_eq]
    intro τ
    have hdu : IsUnit (mat u τ).det := (hu τ).1.isUnit
    letI : Invertible (mat u τ) := Matrix.invertibleOfIsUnitDet _ hdu
    have h1 : (mat u τ).BlockTriangular id := by
      intro a c h
      exact (hu τ).2 a c h
    have h2 := Matrix.blockTriangular_inv_of_blockTriangular h1
    refine ⟨?_, fun a c hac => h2 hac⟩
    show ((mat u τ)⁻¹).det ≠ 0
    exact (Matrix.isUnit_nonsing_inv_det _ hdu).ne_zero
  · funext τ
    show mat y τ * mat u τ * (mat u τ)⁻¹ = mat y τ
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu τ).1.isUnit, Matrix.mul_one]
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (x1 : Frame X.Ψ r) {Δ : Frame X.Ψ r → ℂ} {zOf : Frame X.Ψ r → V (nd X)}
    {bOf : Frame X.Ψ r → Frame X.Ψ r}
    (hdec : ∀ x ∈ X.dom, Δ x ≠ 0 → zOf x ∈ OmF X x1 ∧ bOf x ∈ Bor X.Ψ r ∧
      x = rmul (cpt X x1 (zOf x)) (bOf x))
    (hlast : ∀ z ∈ OmF X x1, ∀ b ∈ Bor X.Ψ r, Δ (rmul (cpt X x1 z) b) ≠ 0 ∧
      zOf (rmul (cpt X x1 z) b) = z ∧ bOf (rmul (cpt X x1 z) b) = b)
    (ρ : ℝ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    rmul x b ∈ Nset X Δ zOf ρ ↔ x ∈ Nset X Δ zOf ρ := by
  unfold Nset
  constructor
  · rintro ⟨⟨hxb, hΔ⟩, hball⟩
    obtain ⟨hz, hβ, heq⟩ := hdec _ hxb hΔ
    obtain ⟨v, hv, hcancel⟩ := exists_mem_bor_rmul_rmul_eq X hb
    have hx' : x = rmul (cpt X x1 (zOf (rmul x b))) (rmul (bOf (rmul x b)) v) := by
      rw [← rmul_assoc_upper_bounds, ← heq, hcancel]
    obtain ⟨hΔx, hzx, -⟩ := hlast _ hz _ (rmul_mem_bor_of_mem X hβ hv)
    rw [← hx'] at hΔx hzx
    exact ⟨⟨hx, hΔx⟩, by rw [Set.mem_preimage, hzx]; exact hball⟩
  · rintro ⟨⟨-, hΔ⟩, hball⟩
    obtain ⟨hz, hβ, heq⟩ := hdec _ hx hΔ
    have hxb : rmul x b = rmul (cpt X x1 (zOf x)) (rmul (bOf x) b) := by
      rw [← rmul_assoc_upper_bounds, ← heq]
    obtain ⟨hΔxb, hzxb, -⟩ := hlast _ hz _ (rmul_mem_bor_of_mem X hβ hb)
    rw [← hxb] at hΔxb hzxb
    exact ⟨⟨rmul_mem_dom' X hx hb, hΔxb⟩, by rw [Set.mem_preimage, hzxb]; exact hball⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
