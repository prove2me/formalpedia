-- Prove2me | solution 1 for ElliottHalberstam.le_of_half_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:36.081219+00:00
-- url     : https://prove2.me/submissions/fc7ee0c2-8cb6-49af-a522-e5a1ed75338a

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution {d lam B : ℝ} (hd : 0 < d) (hd8 : d ≤ 1 / 8) (hlam : 0 ≤ lam)
    (hB : 1 ≤ B) {M : ℕ} (hM : (M : ℝ) ≤ 4 * Real.log (8 * B) + 2)
    (h : 1 / 2 ≤ lam * (1 / d + M * (1 + d) ^ M)) :
    d ≤ 12 * (8 * B) ^ (8 * d) * lam := by
  have hL : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by linarith)
  set x : ℝ := d * M with hx
  have hx0 : 0 ≤ x := by positivity
  have hexp1 : (1 + d) ^ M ≤ Real.exp x := by
    calc (1 + d) ^ M ≤ Real.exp d ^ M :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp d]) M
      _ = Real.exp x := by rw [← Real.exp_nat_mul, hx, mul_comm]
  have hexp0 : 0 < Real.exp x := Real.exp_pos x
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hMle : (M : ℝ) ≤ Real.exp x / d := by
    rw [le_div_iff₀ hd, mul_comm]; exact hxe
  have hone : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
  have h1 : 1 / d + M * (1 + d) ^ M ≤ 2 * Real.exp (2 * x) / d := by
    have ha : (M : ℝ) * (1 + d) ^ M ≤ Real.exp x / d * Real.exp x :=
      mul_le_mul hMle hexp1 (by positivity) (by positivity)
    have hb : 1 / d ≤ Real.exp x * Real.exp x / d := by
      gcongr; nlinarith
    have hc : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    rw [hc]
    have hd : Real.exp x / d * Real.exp x = Real.exp x * Real.exp x / d := by ring
    have he : 2 * (Real.exp x * Real.exp x) / d
        = Real.exp x * Real.exp x / d + Real.exp x * Real.exp x / d := by ring
    linarith
  have h2 : 1 / 2 ≤ lam * (2 * Real.exp (2 * x) / d) :=
    h.trans (mul_le_mul_of_nonneg_left h1 hlam)
  have h3 : d ≤ 4 * lam * Real.exp (2 * x) := by
    have : lam * (2 * Real.exp (2 * x) / d) = 2 * lam * Real.exp (2 * x) / d := by ring
    rw [this, le_div_iff₀ hd] at h2
    linarith
  have h4 : Real.exp (2 * x) ≤ 3 * (8 * B) ^ (8 * d) := by
    have hle : 2 * x ≤ Real.log (8 * B) * (8 * d) + 1 := by
      rw [hx]
      have := mul_le_mul_of_nonneg_left hM hd.le
      nlinarith
    calc Real.exp (2 * x) ≤ Real.exp (Real.log (8 * B) * (8 * d) + 1) := Real.exp_le_exp.mpr hle
      _ = (8 * B) ^ (8 * d) * Real.exp 1 := by
          rw [Real.exp_add, Real.rpow_def_of_pos (by linarith)]
      _ ≤ (8 * B) ^ (8 * d) * 3 :=
          mul_le_mul_of_nonneg_left (by have := Real.exp_one_lt_d9; linarith)
            (Real.rpow_nonneg (by linarith) _)
      _ = 3 * (8 * B) ^ (8 * d) := mul_comm _ _
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * lam)
  linarith
