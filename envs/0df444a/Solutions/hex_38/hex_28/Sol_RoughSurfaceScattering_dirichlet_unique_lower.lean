-- Prove2me | solution 1 for RoughSurfaceScattering.dirichlet_unique_lower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:06:24.598319+00:00
-- url     : https://prove2.me/submissions/0491ba8c-a38e-43a3-b31f-270b790b54f8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f3.hex_e2.Thm_RoughSurfaceScattering_dirichlet_unique_upper


open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace DR

lemma lap_comp_iso (g : R2 ≃ₗᵢ[ℝ] R2) (u : R2 → ℂ) (x : R2) :
    Laplacian.laplacian (u ∘ g) x = Laplacian.laplacian u (g x) := by
  have hit : iteratedFDeriv ℝ 2 (u ∘ g) x =
      (iteratedFDeriv ℝ 2 u (g x)).compContinuousLinearMap fun _ => (g : R2 →L[ℝ] R2) := by
    simp only [← iteratedFDerivWithin_univ]
    have := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
      (mem_univ (g x)) 2
    simpa using this
  let v := stdOrthonormalBasis ℝ R2
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ g) v,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (v.map g)]
  simp only [hit]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j; fin_cases j <;> simp

/-- the reflection `(x₁, x₂) ↦ (x₁, -x₂)` as a linear isometry -/
noncomputable def sg : R2 ≃ₗᵢ[ℝ] R2 where
  toFun x := pt (x 0) (-(x 1))
  invFun x := pt (x 0) (-(x 1))
  map_add' x y := by ext i; fin_cases i <;> simp [pt]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [pt]
  left_inv x := by ext i; fin_cases i <;> simp [pt]
  right_inv x := by ext i; fin_cases i <;> simp [pt]
  norm_map' x := by
    show ‖(pt (x 0) (-(x 1)) : R2)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [pt]

@[simp] lemma sg0 (x : R2) : sg x 0 = x 0 := by simp [sg, pt]
@[simp] lemma sg1 (x : R2) : sg x 1 = -(x 1) := by simp [sg, pt]
@[simp] lemma sgsg (x : R2) : sg (sg x) = x := by ext i; fin_cases i <;> simp
lemma sg_pt (t h : ℝ) : sg (pt t h) = pt t (-h) := by ext i; fin_cases i <;> simp [pt]

end DR


open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace DR

lemma phi_congr_norm (k : ℝ) (a b c d : R2) (h : ‖a - b‖ = ‖c - d‖) : Phi k a b = Phi k c d := by
  unfold Phi; rw [h]

lemma dPhi_sg (k : ℝ) (x : R2) (s h : ℝ) :
    dPhi_dy2 k (sg x) (pt s (-h)) = -dPhi_dy2 k x (pt s h) := by
  unfold dPhi_dy2
  have e0 : (pt s (-h) : R2) 0 = s := by simp [pt]
  have e1 : (pt s (-h) : R2) 1 = -h := by simp [pt]
  have e0' : (pt s h : R2) 0 = s := by simp [pt]
  have e1' : (pt s h : R2) 1 = h := by simp [pt]
  rw [e0, e1, e0', e1']
  have hfun : (fun r => Phi k (sg x) (pt s r)) = fun r => Phi k x (pt s (-r)) := by
    funext r; apply phi_congr_norm
    have h2 : ∀ a b : R2, ‖a - b‖ = √((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := fun a b => by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]
    rw [h2, h2]; congr 1; simp [pt]; ring
  have hc := deriv_comp_neg (f := fun t => Phi k x (pt s t)) (x := -h)
  simp only [neg_neg] at hc
  rw [hfun, hc]

lemma bc_neg {f : ℝ → ℝ} (hf : IsBC1Alpha 1 f) : IsBC1Alpha 1 (fun t => -f t) := by
  obtain ⟨hd, hc, ⟨C1, h1⟩, ⟨C2, h2⟩, ⟨C3, h3⟩⟩ := hf
  have hder : deriv (fun t => -f t) = fun t => -deriv f t := by
    funext t; exact deriv.neg
  refine ⟨hd.neg, ?_, ⟨C1, fun t => by simpa using h1 t⟩, ⟨C2, fun t => by rw [hder]; simpa using h2 t⟩,
    ⟨C3, fun s t => ?_⟩⟩
  · rw [hder]; exact hc.neg
  · rw [hder]; have := h3 s t; rw [show -deriv f s - -deriv f t = -(deriv f s - deriv f t) by ring,
      abs_neg]; exact this

lemma pre_D (f : ℝ → ℝ) : sg ⁻¹' Dminus f = Dplus (fun t => -f t) := by
  ext y; simp only [mem_preimage, Dminus, Dplus, mem_setOf_eq, sg0, sg1]; constructor <;> intro h <;> linarith

lemma pre_U (h : ℝ) : sg ⁻¹' Uminus h = Uplus (-h) := by
  ext y; simp only [mem_preimage, Uminus, Uplus, mem_setOf_eq, sg1]; constructor <;> intro h <;> linarith

lemma pre_strip (f : ℝ → ℝ) (h : ℝ) :
    sg ⁻¹' stripMinus f h = stripPlus (fun t => -f t) (-h) := by
  unfold stripMinus stripPlus
  rw [preimage_diff, ← pre_D, ← pre_U]
  congr 1
  exact (sg.toHomeomorph.preimage_closure _)

theorem lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : h < finf f) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dminus f)) (hb : IsBC1On (stripMinus f h) w Dw)
    (hH : IsHelmholtzOn (Dminus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsDPRC (Dminus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∀ x ∈ Dminus f, w x = 0 := by
  set f' : ℝ → ℝ := fun t => -f t
  set w' : R2 → ℂ := w ∘ sg
  set L : R2 →L[ℝ] R2 := (sg : R2 →L[ℝ] R2)
  set Dw' : R2 → (R2 →L[ℝ] ℂ) := fun y => (Dw (sg y)).comp L
  have hfb : ∃ C, ∀ t, |f t| ≤ C := hf.2.2.1
  obtain ⟨Cf, hCf⟩ := hfb
  have hbdd : BddBelow (range f) := ⟨-Cf, by rintro _ ⟨t, rfl⟩; linarith [abs_le.mp (hCf t)]⟩
  have hh' : fsup f' < -h := by
    unfold fsup
    refine lt_of_le_of_lt (ciSup_le fun t => ?_) (neg_lt_neg hh)
    exact neg_le_neg (ciInf_le hbdd t)
  have hHel : ∀ G : Set R2, IsHelmholtzOn G k w → IsHelmholtzOn (sg ⁻¹' G) k w' := by
    intro G hG y hy
    show Laplacian.laplacian (w ∘ sg) y + _ * w (sg y) = 0
    rw [lap_comp_iso]; exact hG _ hy
  have hmaps : ∀ S : Set R2, MapsTo sg (sg ⁻¹' S) S := fun S y hy => hy
  have hsgc : ContDiff ℝ 2 (sg : R2 → R2) := sg.toContinuousLinearEquiv.contDiff
  have hc' : ContDiffOn ℝ 2 w' (Dplus f') := by
    rw [← pre_D]; exact hc.comp hsgc.contDiffOn (hmaps _)
  have hb' : IsBC1On (stripPlus f' (-h)) w' Dw' := by
    obtain ⟨⟨hcu, hcD, hder⟩, C, hC⟩ := hb
    rw [← pre_strip]
    refine ⟨⟨hcu.comp sg.continuous.continuousOn (hmaps _),
      (hcD.comp sg.continuous.continuousOn (hmaps _)).clm_comp continuousOn_const, fun y hy => ?_⟩,
      C, fun y hy => ⟨hC _ hy |>.1, ?_⟩⟩
    · have hy' : sg y ∈ interior (stripMinus f h) := by
        have e : interior (sg ⁻¹' stripMinus f h) = sg ⁻¹' interior (stripMinus f h) :=
          (sg.toHomeomorph.preimage_interior _).symm
        rw [e] at hy; exact hy
      exact (hder _ hy').comp y L.hasFDerivAt
    · calc ‖(Dw (sg y)).comp L‖ ≤ ‖Dw (sg y)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * 1 := by
            have h1 : ‖L‖ ≤ 1 := sg.toLinearIsometry.norm_toContinuousLinearMap_le
            exact mul_le_mul (hC _ hy).2 h1 (norm_nonneg _) (le_trans (norm_nonneg _) (hC _ hy).1)
        _ = C := mul_one C
  have hH' : IsHelmholtzOn (Dplus f') k w' := by rw [← pre_D]; exact hHel _ hH
  have hgr' : ∃ β C : ℝ, ∀ x ∈ Dplus f', 1 ≤ |x 1| → |x 1| ^ β * ‖w' x‖ ≤ C := by
    obtain ⟨β, C, hβ⟩ := hgr
    refine ⟨β, C, fun x hx h1 => ?_⟩
    rw [← pre_D] at hx
    have := hβ _ hx (by simpa using h1)
    simpa [w', Function.comp] using this
  have hrc' : IsUPRC (Dplus f') k w' := by
    obtain ⟨-, h0, φ, hφ, hsub, hrep⟩ := hrc
    refine ⟨hH', -h0, φ, hφ, ?_, fun y hy => ?_⟩
    · rw [← pre_D, ← pre_U]; exact preimage_mono hsub
    · have hy' : sg y ∈ Uminus h0 := by
        show sg y 1 < h0; simp only [sg1]; have : -h0 < y 1 := hy; linarith
      show w (sg y) = _
      rw [hrep _ hy']
      have : ∀ t, dPhi_dy2 k (sg y) (pt t h0) * φ t = -(dPhi_dy2 k y (pt t (-h0)) * φ t) := fun t => by
        have := dPhi_sg k y t (-h0); rw [neg_neg] at this; rw [this]; ring
      simp_rw [this, integral_neg]; ring
  have hw' : ∀ s, w' (gpt f' s) = 0 := fun s => by
    show w (sg (pt s (-f s))) = 0
    rw [sg_pt, neg_neg]; exact hw s
  have key := dirichlet_unique_upper f' (bc_neg hf) k hk w' (-h) hh' Dw' hc' hb' hH' hgr' hrc' hw'
  intro x hx
  have hx' : sg x ∈ Dplus f' := by rw [← pre_D]; show sg (sg x) ∈ Dminus f; rw [sgsg]; exact hx
  have := key _ hx'
  simpa [w'] using this

end DR


open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : h < finf f) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dminus f)) (hb : IsBC1On (stripMinus f h) w Dw)
    (hH : IsHelmholtzOn (Dminus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsDPRC (Dminus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∀ x ∈ Dminus f, w x = 0 :=
  DR.lower f hf k hk w h hh Dw hc hb hH hgr hrc hw
