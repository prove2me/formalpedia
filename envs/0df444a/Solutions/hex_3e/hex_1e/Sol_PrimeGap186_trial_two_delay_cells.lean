-- Prove2me | solution 1 for PrimeGap186.trial_two_delay_cells
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:39:37.483109+00:00
-- url     : https://prove2.me/submissions/464da27f-21c5-47f9-9eea-4ca3842d79fc

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
namespace PrimeGap186

theorem dickman_two_delays (k : ℝ) (hk : 0 < k) (ρ : ℝ → ℝ)
    (base : ∀ x ∈ Set.Icc (0:ℝ) k, ρ x = 1)
    (delay : ∀ a b : ℝ, k ≤ a → a ≤ b → b ≤ 3*k →
      ρ b = ρ a - ∫ u in a..b, ρ (u-k) / u)
    (x : ℝ) (hx : 0 ≤ x) (hmax : x ≤ 3*k) :
    ρ x = if x ≤ k then 1 else
      1 - Real.log (x/k) + if x ≤ 2*k then 0 else
        ∫ u in 2*k..x, Real.log ((u-k)/k) / u := by
  have first (y : ℝ) (hy : k ≤ y) (hy' : y ≤ 2*k) : ρ y = 1 - Real.log (y/k) := by
    rw [delay k y le_rfl hy (by linarith), base k ⟨hk.le,le_rfl⟩,
      ← integral_inv_of_pos hk (hk.trans_le hy)]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hy]
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := hu
    dsimp only
    rw [base (u-k) ⟨by linarith, by linarith⟩, one_div]
  split_ifs with h h'
  · exact base x ⟨hx,h⟩
  · rw [add_zero]
    exact first x (le_of_not_ge h) h'
  · have h2 : 2*k ≤ x := le_of_not_ge h'
    have hpos : 0 < 2*k := by positivity
    have hu (u : ℝ) (h : u ∈ Set.uIcc (2*k) x) : 0 < u ∧ 0 < (u-k)/k := by
      rw [Set.uIcc_of_le h2] at h
      exact ⟨hpos.trans_le h.1, div_pos (by linarith [h.1]) hk⟩
    have hf : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (2*k) x :=
      (continuousOn_id.inv₀ (fun u h => (hu u h).1.ne')).intervalIntegrable
    have hg : IntervalIntegrable (fun u : ℝ => Real.log ((u-k)/k) / u) volume (2*k) x :=
      (((continuousOn_id.sub continuousOn_const).div_const k).log
        (fun u h => (hu u h).2.ne') |>.div continuousOn_id
          (fun u h => (hu u h).1.ne')).intervalIntegrable
    have eq : (∫ u in 2*k..x, ρ (u-k) / u) =
        ∫ u in 2*k..x, u⁻¹ - Real.log ((u-k)/k) / u := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le h2]
      intro u h
      obtain ⟨ha,hb⟩ := h
      dsimp only
      rw [first (u-k) (by linarith) (by linarith), sub_div, one_div]
    rw [delay _ _ (by linarith : k ≤ 2*k) h2 hmax, first _ (by linarith) le_rfl,
      eq, intervalIntegral.integral_sub hf hg, integral_inv_of_pos hpos (hpos.trans_le h2),
      Real.log_div (hpos.trans_le h2).ne' hk.ne', Real.log_div hpos.ne' hk.ne',
      Real.log_div (hpos.trans_le h2).ne' hpos.ne']
    ring
end PrimeGap186

open PrimeGap186
theorem solution (k : ℕ) (hk : k ∈ ({68225,49152,46580} : Finset ℕ))
    (ρ : ℝ → ℝ)
    (base : ∀ x ∈ Set.Icc (0:ℝ) (k:ℝ), ρ x = 1)
    (delay : ∀ a b : ℝ, (k:ℝ) ≤ a → a ≤ b → b ≤ 3*(k:ℝ) →
      ρ b = ρ a - ∫ u in a..b, ρ (u-k) / u)
    (j : Fin 98264) :
    let f := fun x : ℝ => if x ≤ k then (1:ℝ) else
      1 - Real.log (x/k) + if x ≤ 2*(k:ℝ) then 0 else
        ∫ u in 2*(k:ℝ)..x, Real.log ((u-k)/k) / u
    (∫ x in (j.val:ℝ)..(j.val:ℝ)+1, ρ x) =
      if j.val < k then 1 else ∫ x in (j.val:ℝ)..(j.val:ℝ)+1, f x := by
  intro f
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : (j.val:ℝ)+1 ≤ 3*(k:ℝ) := by exact_mod_cast (show j.val + 1 ≤ 3*k by omega)
  have le : (j.val:ℝ) ≤ (j.val:ℝ)+1 := by linarith
  split_ifs with hj
  · have e : (∫ x in (j.val:ℝ)..(j.val:ℝ)+1, ρ x) =
        ∫ _x in (j.val:ℝ)..(j.val:ℝ)+1, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le le]
      intro x hx
      exact base x ⟨le_trans (Nat.cast_nonneg _) hx.1,
        hx.2.trans (by exact_mod_cast (Nat.succ_le_of_lt hj))⟩
    rw [e, intervalIntegral.integral_const]
    simp
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le le]
    intro x hx
    exact dickman_two_delays k hp ρ base delay x
      (le_trans (Nat.cast_nonneg _) hx.1) (hx.2.trans he)
