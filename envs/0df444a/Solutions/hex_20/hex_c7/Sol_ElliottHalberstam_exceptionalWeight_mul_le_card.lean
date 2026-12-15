-- Prove2me | solution 1 for ElliottHalberstam.exceptionalWeight_mul_le_card
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:25:23.366562+00:00
-- url     : https://prove2.me/submissions/fe398336-a39d-4378-8ea4-bc51ee06b42d

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_9a.hex_30.Thm_ElliottHalberstam_le_totient_mul
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem primeWindow_subset (σ θ : ℝ) (x : ℕ) :
    primeWindow σ θ x ⊆ Icc 1 ⌊(x : ℝ) ^ θ⌋₊ := by
  intro q hq
  simp only [primeWindow, mem_Ioc, mem_Icc] at hq ⊢
  omega

theorem primeCut_le {θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    (⌊(x : ℝ) ^ θ⌋₊ : ℝ) ≤ x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) θ)).trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 hθ).trans_eq (Real.rpow_one _))

theorem primeWindow_mem {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) : 1 ≤ q ∧ q ≤ x := by
  obtain ⟨h, h'⟩ := mem_Icc.mp (primeWindow_subset σ θ x hq)
  exact ⟨h, h'.trans (Nat.cast_le.mp (primeCut_le hθ hx))⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalWeight σ θ A x * (x : ℝ) ^ σ ≤
      ((exceptionalModuli σ θ A x).card : ℝ) * (3 * Real.log x) := by
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  rw [exceptionalWeight, sum_mul]
  calc
    _ ≤ ∑ _q ∈ exceptionalModuli σ θ A x, 3 * Real.log x := by
      refine sum_le_sum fun q hq ↦ ?_
      have hw : q ∈ primeWindow σ θ x := (mem_filter.mp hq).1
      obtain ⟨h₁, h₂⟩ := primeWindow_mem hθ hx hw
      have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 h₁
      have hc : (x : ℝ) ^ σ ≤ q := (Nat.lt_of_floor_lt (mem_Ioc.mp hw).1).le
      have ht : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_totient_mul q
      rw [inv_mul_eq_div, div_le_iff₀ hp, mul_comm]
      exact hc.trans (ht.trans (mul_le_mul_of_nonneg_left
        (natLog_add_one_le hx' (by exact_mod_cast h₂ : (q : ℝ) ≤ x)) hp.le))
    _ = _ := by rw [sum_const, nsmul_eq_mul]
