-- Prove2me | solution 1 for MathlibGap.exists_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:11:00.751193+00:00
-- url     : https://prove2.me/submissions/48ea48e5-109e-4859-9b99-f1462584d7a6

import Mathlib

open scoped Matrix

theorem solution (k l : ℕ) (C : Matrix (Fin k) (Fin (k + l)) ℝ) (hC : C.rank = k) :
    ∃ P : Matrix (Fin (k + l)) (Fin (k + l)) ℝ, IsUnit P ∧
      C * P = Matrix.of fun i j => if j = Fin.castAdd l i then 1 else 0 := by
  let f := C.mulVecLin
  have hrange : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hC
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hrange
  have hker : Module.finrank ℝ (LinearMap.ker f) = l := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top] at this
    simp at this
    omega
  let e : (Fin l → ℝ) ≃ₗ[ℝ] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ (by simp [hker])
  let φ : (Fin (k + l) → ℝ) →ₗ[ℝ] (Fin (k + l) → ℝ) :=
    g ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd l) +
      (LinearMap.ker f).subtype ∘ₗ e.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.natAdd k)
  have hfφ : ∀ x, f (φ x) = fun i => x (Fin.castAdd l i) := by
    intro x
    have h1 : f (g (fun i => x (Fin.castAdd l i))) = fun i => x (Fin.castAdd l i) :=
      LinearMap.congr_fun hg _
    have h2 := (e (fun i => x (Fin.natAdd k i))).2
    rw [LinearMap.mem_ker] at h2
    change f (g (fun i => x (Fin.castAdd l i)) + (e (fun i => x (Fin.natAdd k i)) : _)) = _
    rw [map_add]
    rw [h2, add_zero]
    exact h1
  refine ⟨LinearMap.toMatrix' φ, ?_, ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    have : (LinearMap.toMatrix' φ).mulVec = φ := funext fun x => LinearMap.toMatrix'_mulVec φ x
    rw [this, injective_iff_map_eq_zero]
    intro x hx
    have ha : (fun i => x (Fin.castAdd l i)) = 0 := by
      rw [← hfφ, hx, map_zero]
    have hb : e (fun i => x (Fin.natAdd k i)) = 0 := by
      have : φ x = g (fun i => x (Fin.castAdd l i)) + (e (fun i => x (Fin.natAdd k i)) : _) := rfl
      rw [ha, map_zero, zero_add, hx] at this
      exact Subtype.ext this.symm
    rw [map_eq_zero_iff _ e.injective] at hb
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact congr_fun ha i
    · exact congr_fun hb i
  · ext i j
    have := congr_fun (hfφ (Pi.single j 1)) i
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
    simp only [LinearMap.toMatrix'_apply]
    rw [this, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
