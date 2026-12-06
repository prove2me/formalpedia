-- Prove2me | solution 1 for OneStepProx.minimizer_mem_scaledProx
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:46:58.204734+00:00
-- url     : https://prove2.me/submissions/728e7a64-53c6-45aa-8f27-7bf22bbb97f3

import Mathlib
import Definitions.hex_97.hex_19.Def_OneStepProx_scaledSqNorm
import Definitions.hex_6f.hex_6c.Def_OneStepProx_IsProperConvex
import Definitions.hex_a0.hex_62.Def_OneStepProx_scaledProx

open scoped RealInnerProductSpace
open Filter Topology

open OneStepProx in
/-- First-order optimality of a minimizer of `g + h` with `h` convex on `D`. -/
lemma OneStepProx_minimizer_firstOrder {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsProperConvex D h)
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) (hx : x ∈ D)
    (hmin : ∀ w ∈ D, g x + h x ≤ g w + h w) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ D) :
    0 ≤ h w - h x + ⟪gradient g x, w - x⟫ := by
  set φ : ℝ → ℝ := fun t => g (x + t • (w - x))
  have hline : HasDerivAt (fun t : ℝ => x + t • (w - x)) (w - x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (w - x)).const_add x
  have hgrad : fderiv ℝ g x (w - x) = ⟪gradient g x, w - x⟫ := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have hφ : HasDerivAt φ ⟪gradient g x, w - x⟫ 0 := by
    have h0 : x + (0:ℝ) • (w - x) = x := by simp
    have hf : HasFDerivAt g (fderiv ℝ g x) (x + (0:ℝ) • (w - x)) := by
      rw [h0]; exact hg.hasFDerivAt
    rw [← hgrad]
    exact hf.comp_hasDerivAt (0:ℝ) hline
  have hT := hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), h x - h w ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have e : (1 - t) • x + t • w = x + t • (w - x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hmem : x + t • (w - x) ∈ D := by
      have := hh.2.1 hx hw (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      rwa [e] at this
    have hconv : h (x + t • (w - x)) ≤ (1 - t) * h x + t * h w := by
      have := hh.2.2 hx hw (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      rw [e] at this; simpa [smul_eq_mul] using this
    have hm := hmin _ hmem
    have hφ0 : φ 0 = g x := by simp [φ]
    simp only [zero_add, hφ0, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht0]
    simp only [φ]
    nlinarith
  have := ge_of_tendsto hT hev
  linarith

open OneStepProx in
theorem solution {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsProperConvex D h)
    {xstar : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g xstar) (hx : xstar ∈ D)
    (hmin : ∀ w ∈ D, g xstar + h xstar ≤ g w + h w) :
    xstar ∈ scaledProx C D h (xstar - Matrix.toEuclideanLin C⁻¹ (gradient g xstar)) := by
  set A := Matrix.toEuclideanLin C
  set v := gradient g xstar
  set e := Matrix.toEuclideanLin C⁻¹ v
  have hpos : A.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hC.posSemidef
  have hsym : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫ := fun x y => (hpos.1 x y).symm
  have hAe : A e = v := by
    have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
    simp only [A, e, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv C hu, Matrix.one_mulVec]
  refine ⟨hx, fun w hw => ?_⟩
  have hfo := OneStepProx_minimizer_firstOrder hh hg hx hmin hw
  have hu : 0 ≤ ⟪w - xstar, A (w - xstar)⟫ := by
    simpa [real_inner_comm] using hpos.2 (w - xstar)
  have e1 : xstar - (xstar - e) = e := by abel
  have e2 : w - (xstar - e) = (w - xstar) + e := by abel
  unfold scaledSqNorm
  rw [e1, e2, map_add, inner_add_left, inner_add_right, inner_add_right, hAe,
    hsym e (w - xstar), hAe]
  rw [real_inner_comm v (w - xstar)]
  nlinarith
