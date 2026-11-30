-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_reduced_qp_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:05.780277+00:00
-- url     : https://prove2.me/submissions/22dbdbd2-9e3d-4a53-b7a7-3f357b83f556

import Mathlib

open Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) (D : Fin k → ℝ) :
    (∃! θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1) ∧
    ∀ θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1 →
      ∀ ν : Fin k → ℝ, (∀ r, ν r ≤ D r) → ∑ r, ν r = ∑ r, D r - 1 →
        ν ≠ (fun r => min θ (D r)) → ∑ r, (min θ (D r)) ^ 2 < ∑ r, (ν r) ^ 2 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨rM, -, hrM⟩ := exists_max_image univ D univ_nonempty
  obtain ⟨rm, -, hrm⟩ := exists_min_image univ D univ_nonempty
  set g : ℝ → ℝ := fun θ => ∑ r, min θ (D r) with hg
  have hgc : Continuous g := continuous_finset_sum _ fun r _ => continuous_id.min continuous_const
  -- any solution is < max D
  have hlt : ∀ θ, g θ = ∑ r, D r - 1 → θ < D rM := by
    intro θ hθ
    by_contra hcon
    push Not at hcon
    have : g θ = ∑ r, D r := sum_congr rfl fun r _ => min_eq_right ((hrM r (mem_univ _)).trans hcon)
    rw [this] at hθ; linarith
  refine ⟨?_, ?_⟩
  · -- existence by IVT, uniqueness by strict monotonicity below max D
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set θ0 := D rm - 1 with hθ0
    have hg0 : g θ0 ≤ ∑ r, D r - 1 := by
      have : g θ0 = k * θ0 := by
        simp only [hg]
        rw [sum_congr rfl fun r _ => min_eq_left (by linarith [hrm r (mem_univ _)] : θ0 ≤ D r)]
        simp
      rw [this]
      have : (k : ℝ) * D rm ≤ ∑ r, D r := by
        have := sum_le_sum fun r (_ : r ∈ univ) => hrm r (mem_univ _)
        simpa using this
      nlinarith
    have hgM : ∑ r, D r - 1 ≤ g (D rM) := by
      have : g (D rM) = ∑ r, D r := sum_congr rfl fun r _ => min_eq_right (hrM r (mem_univ _))
      rw [this]; linarith
    have hle : θ0 ≤ D rM := by linarith [hrm rM (mem_univ _)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hle hgc.continuousOn ⟨hg0, hgM⟩
    refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
    by_contra hne
    have h1 := hlt θ hθ
    have h2 := hlt θ' hθ'
    have mono : ∀ a b, a < b → b < D rM → g a < g b := by
      intro a b hab hb
      simp only [hg]
      refine sum_lt_sum (fun r _ => min_le_min_right _ hab.le) ⟨rM, mem_univ _, ?_⟩
      rw [min_eq_left (by linarith), min_eq_left hb.le]; exact hab
    rcases lt_or_gt_of_ne hne with h | h
    · have := mono θ' θ h h1; linarith
    · have := mono θ θ' h h2; linarith
  · intro θ hθ ν hν hsum hne
    set s : Fin k → ℝ := fun r => min θ (D r) with hs
    -- ∑ s (ν - s) ≥ 0
    have hcross : 0 ≤ ∑ r, s r * (ν r - s r) := by
      have h0 : ∑ r, θ * (ν r - s r) = 0 := by
        rw [← mul_sum, sum_sub_distrib, hsum]; simp only [hs]; rw [hθ]; ring
      have : ∑ r, s r * (ν r - s r) = ∑ r, (s r - θ) * (ν r - s r) := by
        have : ∑ r, (s r - θ) * (ν r - s r) = ∑ r, s r * (ν r - s r) - ∑ r, θ * (ν r - s r) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
        rw [this, h0, sub_zero]
      rw [this]
      refine sum_nonneg fun r _ => ?_
      by_cases hr : θ ≤ D r
      · simp [hs, min_eq_left hr]
      · push Not at hr
        have e : s r = D r := min_eq_right hr.le
        rw [e]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hν r])
    have hpos : 0 < ∑ r, (ν r - s r) ^ 2 := by
      obtain ⟨r, hr⟩ : ∃ r, ν r ≠ s r := by
        by_contra h; push Not at h; exact hne (funext h)
      refine sum_pos' (fun r _ => sq_nonneg _) ⟨r, mem_univ _, ?_⟩
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hr)))
    have : ∑ r, (ν r) ^ 2 = ∑ r, (s r) ^ 2 + ∑ r, (ν r - s r) ^ 2 + 2 * ∑ r, s r * (ν r - s r) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [this]; linarith
