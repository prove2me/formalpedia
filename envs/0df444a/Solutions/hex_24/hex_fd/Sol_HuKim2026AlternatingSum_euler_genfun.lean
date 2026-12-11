-- Prove2me | solution 1 for HuKim2026AlternatingSum.euler_genfun
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:10:02.931429+00:00
-- url     : https://prove2.me/submissions/28ae9830-8f66-4f21-b052-2a5f732db26a

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_35.hex_c3.Thm_HuKim2026AlternatingSum_intertwine
import Theorems.hex_45.hex_7e.Thm_HuKim2026AlternatingSum_eps_eq_avgInv
import Theorems.hex_b7.hex_67.Thm_HuKim2026AlternatingSum_existsUnique_companion
import Mathlib

open Polynomial HuKim2026AlternatingSum

namespace HuKimGenfunAux

theorem avgInv_avg (h : ℚ[X]) : avgInv (avg h) = h :=
  Polynomial.funext fun a => by rw [← eps_eq_avgInv, (intertwine a h 0).1]

theorem avgInv_add_shift (f : ℚ[X]) : avgInv f + shift (avgInv f) = C 2 * f := by
  obtain ⟨g, hg, -⟩ := existsUnique_companion f
  have hg' : g + shift g = C 2 * f := hg
  have h1 : avg g = f := by
    unfold avg
    rw [hg', ← mul_assoc, ← C_mul]
    norm_num
  have h2 : avgInv f = g := by rw [← h1, avgInv_avg]
  rw [h2]
  exact hg'

theorem shift_add' (f g : ℚ[X]) : shift (f + g) = shift f + shift g := by
  simp [shift]

theorem shift_C_mul (c : ℚ) (f : ℚ[X]) : shift (C c * f) = C c * shift f := by
  simp [shift]

theorem shift_sum (n : ℕ) (g : ℕ → ℚ[X]) :
    shift (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, shift (g i) := by
  induction n with
  | zero => simp [shift]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, shift_add', ih]

theorem X_add_one_pow (n : ℕ) :
    ((X : ℚ[X]) + 1) ^ n = ∑ k ∈ Finset.range (n + 1), C (n.choose k : ℚ) * X ^ k := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, map_natCast, mul_comm]

theorem shift_euler (n : ℕ) :
    shift (euler n) = ∑ k ∈ Finset.range (n + 1), C (n.choose k : ℚ) * euler k := by
  obtain ⟨g, -, huniq⟩ := existsUnique_companion (((X : ℚ[X]) + 1) ^ n)
  have h1 : shift (euler n) + shift (shift (euler n)) = C 2 * (X + 1) ^ n := by
    rw [← shift_add', show euler n = avgInv (X ^ n) from rfl, avgInv_add_shift, shift_C_mul]
    simp [shift]
  have h2 : (∑ k ∈ Finset.range (n + 1), C (n.choose k : ℚ) * euler k) +
      shift (∑ k ∈ Finset.range (n + 1), C (n.choose k : ℚ) * euler k) = C 2 * (X + 1) ^ n := by
    rw [shift_sum, ← Finset.sum_add_distrib, X_add_one_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [shift_C_mul, ← mul_add, show euler k = avgInv (X ^ k) from rfl, avgInv_add_shift]
    ring
  rw [huniq _ h1, huniq _ h2]

theorem key (n : ℕ) :
    euler n + ∑ k ∈ Finset.range (n + 1), C (n.choose k : ℚ) * euler k = C 2 * X ^ n := by
  rw [← shift_euler]
  exact avgInv_add_shift (X ^ n)

end HuKimGenfunAux

open HuKimGenfunAux

theorem solution :
    PowerSeries.mk (fun r => C ((r.factorial : ℚ)⁻¹) * euler r) * (1 + PowerSeries.exp ℚ[X]) =
      PowerSeries.C (2 : ℚ[X]) * PowerSeries.mk (fun r => C ((r.factorial : ℚ)⁻¹) * X ^ r) := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_C_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_exp, ← Polynomial.C_eq_algebraMap]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      C ((k.factorial : ℚ)⁻¹) * euler k * C (1 / ((n - k).factorial : ℚ)) =
        C ((n.factorial : ℚ)⁻¹) * (C (n.choose k : ℚ) * euler k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hq : ((k.factorial : ℚ)⁻¹) * (1 / ((n - k).factorial : ℚ)) =
        (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
      rw [Nat.cast_choose ℚ hkn]
      have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
      have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    calc C ((k.factorial : ℚ)⁻¹) * euler k * C (1 / ((n - k).factorial : ℚ))
        = C ((k.factorial : ℚ)⁻¹ * (1 / ((n - k).factorial : ℚ))) * euler k := by
          rw [C_mul]; ring
      _ = C ((n.factorial : ℚ)⁻¹) * (C (n.choose k : ℚ) * euler k) := by
          rw [hq, C_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_add, key,
    show (C (2 : ℚ) : ℚ[X]) = 2 from map_ofNat C 2]
  ring
