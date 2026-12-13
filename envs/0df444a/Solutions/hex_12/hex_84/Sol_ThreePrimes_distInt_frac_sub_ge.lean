-- Prove2me | solution 1 for ThreePrimes.distInt_frac_sub_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:53.712368+00:00
-- url     : https://prove2.me/submissions/cdee443d-783f-41d2-b529-375e6bfdfc54

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs
import Theorems.hex_41.hex_ed.Thm_ThreePrimes_one_div_le_distInt

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

theorem mem_arcIdx {P : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ arcIdx P ↔ 1 ≤ x.1 ∧ x.1 ≤ P ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp [arcIdx, and_assoc]

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes
theorem solution {P : ℕ} {x y : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) (hy : y ∈ arcIdx P)
    (hxy : x ≠ y) : 1 / (P : ℝ) ^ 2 ≤ distInt ((x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1) := by
  obtain ⟨q, a⟩ := x
  obtain ⟨q', a'⟩ := y
  rw [mem_arcIdx] at hx hy
  simp only at hx hy ⊢
  obtain ⟨hq1, hqP, haq, hcop⟩ := hx
  obtain ⟨hq1', hqP', haq', hcop'⟩ := hy
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have heq : (a : ℝ) / q - (a' : ℝ) / q' = (((a * q' - a' * q : ℤ)) : ℝ) / ((q * q' : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [heq]
  have hndvd : ¬ ((q * q' : ℕ) : ℤ) ∣ (a * q' - a' * q : ℤ) := by
    intro hd
    push_cast at hd
    have hc : IsCoprime (a : ℤ) q := Nat.isCoprime_iff_coprime.2 hcop
    have hc' : IsCoprime (a' : ℤ) q' := Nat.isCoprime_iff_coprime.2 hcop'
    -- `q ∣ a q'`, hence `q ∣ q'`; symmetrically `q' ∣ q`
    have h1 : (q : ℤ) ∣ a * q' := by
      have : (q : ℤ) ∣ a * q' - a' * q := dvd_trans (dvd_mul_right _ _) hd
      have h2 : (q : ℤ) ∣ a' * q := dvd_mul_left _ _
      simpa using dvd_add this h2
    have h2 : (q' : ℤ) ∣ a' * q := by
      have : (q' : ℤ) ∣ a * q' - a' * q := dvd_trans (dvd_mul_left _ _) hd
      have h2 : (q' : ℤ) ∣ a * q' := dvd_mul_left _ _
      have := dvd_sub h2 this
      simpa using this
    have hqq' : (q : ℤ) ∣ q' := hc.symm.dvd_of_dvd_mul_left h1
    have hq'q : (q' : ℤ) ∣ q := hc'.symm.dvd_of_dvd_mul_left h2
    have hqeq : q = q' := by
      have := Int.dvd_antisymm (by positivity) (by positivity) hqq' hq'q
      exact_mod_cast this
    subst hqeq
    -- now `q² ∣ (a − a') q`, so `q ∣ a − a'`
    have h3 : (q : ℤ) ∣ (a : ℤ) - a' := by
      have : ((q : ℤ) * q) ∣ ((a : ℤ) - a') * q := by
        have : (a : ℤ) * q - a' * q = ((a : ℤ) - a') * q := by ring
        rwa [← this]
      exact (mul_dvd_mul_iff_right (by positivity : (q : ℤ) ≠ 0)).1 this
    have haa : a = a' := by
      have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd h3 (by
        rw [abs_lt]; constructor <;> omega))
      exact_mod_cast this
    exact hxy (by rw [haa])
  have hpos : 0 < q * q' := Nat.mul_pos hq1 hq1'
  refine le_trans ?_ (one_div_le_distInt hpos hndvd)
  have : ((q * q' : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by
    push_cast; rw [sq]
    exact mul_le_mul (by exact_mod_cast hqP) (by exact_mod_cast hqP') hq0'.le (by positivity)
  exact one_div_le_one_div_of_le (by positivity) this
