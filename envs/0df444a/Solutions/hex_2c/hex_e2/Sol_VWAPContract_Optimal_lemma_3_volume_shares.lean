-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_3_volume_shares
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:58:07.413286+00:00
-- url     : https://prove2.me/submissions/475ba0bf-4886-4d46-a2e9-c782d04b0333

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open MeasureTheory Finset VWAPContract.Optimal

private theorem fb_volume_shares
    (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e)) :
    ∀ (n : ℕ) (e : Fin n → ℝ), (∀ t, 0 < e t) → ∀ t,
      xFB e t = vol (xFB e t) (e t) / ∑ s, vol (xFB e s) (e s) := by
  intro n e he t
  haveI : Nonempty (Fin n) := ⟨t⟩
  have hs : 0 < ∑ i, e i :=
    Finset.sum_pos (fun i _ => he i) Finset.univ_nonempty
  have hpos : ∀ i, 0 < xFB e i := fun i => div_pos (he i) hs
  have hratio : ∀ i, xFB e i / e i = 1 / ∑ j, e j := by
    intro i
    dsimp [xFB]
    field_simp [(he i).ne']
  have hform : ∀ i, vol (xFB e i) (e i) = xFB e i * V (1 / ∑ j, e j) := by
    intro i
    rw [hvform _ _ (hpos i) (he i), hratio i]
  have hsum : ∑ i, vol (xFB e i) (e i) = V (1 / ∑ j, e j) := by
    simp_rw [hform]
    rw [← Finset.sum_mul]
    simp [xFB, ← Finset.sum_div, hs.ne']
  have hv : V (1 / ∑ j, e j) ≠ 0 := by
    intro hzero
    have hp := hvpos (xFB e t) (e t) (hpos t).le (he t)
    rw [hform, hzero, mul_zero] at hp
    exact lt_irrefl 0 hp
  rw [hform, hsum, mul_div_cancel_right₀ _ hv]

theorem solution
    (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e)) :
    ∀ (n : ℕ) (e : Fin n → ℝ), (∀ t, 0 < e t) → ∀ t,
      xFB e t = vol (xFB e t) (e t) / ∑ s, vol (xFB e s) (e s) := by
  exact fb_volume_shares vol V hvpos hvform
