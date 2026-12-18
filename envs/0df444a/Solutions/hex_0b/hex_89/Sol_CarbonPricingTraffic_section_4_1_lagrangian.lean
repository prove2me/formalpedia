-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_1_lagrangian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:56:44.783354+00:00
-- url     : https://prove2.me/submissions/952027e8-bb9e-4642-a89e-af282615ed66

import Mathlib

theorem solution {X J : Type} [AddCommGroup X] [Module ℝ X] [Fintype J]
    (F : Set X) (Φ : X → ℝ) (Ψ G : J → X → ℝ) (α β B : J → ℝ) :
    ((ConvexOn ℝ F Φ) → (∀ j, ConvexOn ℝ F (Ψ j)) → ∀ lam : J → ℝ, (∀ j, 0 ≤ lam j) →
      ConvexOn ℝ F (fun x => Φ x + ∑ j, lam j * Ψ j x)) ∧
    (∀ (lam : J → ℝ) (xs : X), (∀ j, 0 ≤ lam j) → xs ∈ F →
      (∀ j, α j * Ψ j xs + β j ≤ B j) →
      (∀ x ∈ F, Φ xs ≤ Φ x + ∑ j, lam j * (α j * Ψ j x + β j - B j)) →
      Φ xs + ∑ j, lam j * (α j * Ψ j xs + β j - B j) = Φ xs ∧
      (∀ j, lam j * (α j * Ψ j xs + β j - B j) = 0) ∧
      (∀ x ∈ F, Φ xs + ∑ j, lam j * (α j * Ψ j xs + β j - B j) ≤
        Φ x + ∑ j, lam j * (α j * Ψ j x + β j - B j))) ∧
    (∀ xs ∈ F, (∀ j, ∀ x ∈ F, G j x ≤ α j * Ψ j x + β j) →
      (∀ j, α j * Ψ j xs + β j ≤ B j) → ∀ j, G j xs ≤ B j) := by
  refine ⟨fun hΦ hΨ lam hlam => ?_, fun lam xs hlam hxs hfeas hkkt => ?_, fun xs hxs hG hfeas j => ?_⟩
  · have hsum : ConvexOn ℝ F (fun x => ∑ j, lam j * Ψ j x) := by
      have h0 : ConvexOn ℝ F (∑ j, fun x => lam j * Ψ j x) :=
        Finset.sum_induction _ (fun g => ConvexOn ℝ F g) (fun a b ha hb => ha.add hb)
          (convexOn_const (0 : ℝ) hΦ.1)
          (fun j _ => by simpa [smul_eq_mul] using (hΨ j).smul (hlam j))
      have he : (∑ j, fun x => lam j * Ψ j x) = (fun x => ∑ j, lam j * Ψ j x) := by
        funext x; simp [Finset.sum_apply]
      rw [he] at h0; exact h0
    exact hΦ.add hsum
  · have hterm : ∀ j, lam j * (α j * Ψ j xs + β j - B j) ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (hlam j) (by linarith [hfeas j])
    have hle : ∑ j, lam j * (α j * Ψ j xs + β j - B j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => hterm j
    have hge := hkkt xs hxs
    have hsum0 : ∑ j, lam j * (α j * Ψ j xs + β j - B j) = 0 := by linarith
    have hall : ∀ j, lam j * (α j * Ψ j xs + β j - B j) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hterm j)).mp hsum0
      exact fun j => h j (Finset.mem_univ j)
    refine ⟨by rw [hsum0, add_zero], hall, fun x hx => ?_⟩
    rw [hsum0, add_zero]
    exact hkkt x hx
  · exact (hG j xs hxs).trans (hfeas j)
