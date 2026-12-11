-- Prove2me | solution 1 for HuKim2026AlternatingSum.digits_congruence
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:16.930149+00:00
-- url     : https://prove2.me/submissions/21525dc0-b898-483b-bc3d-4ad44da2b0d6

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_30.hex_e7.Thm_HuKim2026AlternatingSum_branches
import Theorems.hex_2d.hex_ea.Thm_HuKim2026AlternatingSum_avgInv_int
import Mathlib

open Polynomial HuKim2026AlternatingSum

theorem solution (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (f0 : ℤ[X]) :
    ∃ (s : ℕ) (c : ℤ), (2 : ℚ) ^ s * Lam (f0.map (Int.castRingHom ℚ)) = c ∧
      ∀ N : ℕ, ∃ q : ℤ,
        (2 : ℚ) ^ s * S (p ^ N) (f0.map (Int.castRingHom ℚ)) - c = (p : ℚ) ^ N * q := by
  obtain ⟨s, G, hG⟩ := avgInv_int f0
  have hGeval : ∀ k : ℤ, ((G.eval k : ℤ) : ℚ) =
      2 ^ s * (avgInv (f0.map (Int.castRingHom ℚ))).eval (k : ℚ) := by
    intro k
    have h := congrArg (Polynomial.eval (k : ℚ)) hG
    rw [eval_intCast_map, eval_mul, eval_C] at h
    simpa using h
  have e : (avgInv (f0.map (Int.castRingHom ℚ))).eval 0 = Lam (f0.map (Int.castRingHom ℚ)) := rfl
  have h0 := hGeval 0
  rw [Int.cast_zero, e] at h0
  refine ⟨s + 1, 2 * G.eval 0, ?_, fun N => ?_⟩
  · rw [pow_succ]
    push_cast
    linear_combination (-2 : ℚ) * h0
  · obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub ((p ^ N : ℕ) : ℤ) 0 G
    refine ⟨q, ?_⟩
    have hodd : Odd (p ^ N) := (hp.out.odd_of_ne_two hp2).pow
    have hb := (branches (f0.map (Int.castRingHom ℚ)) (p ^ N)).2 hodd
    have h1 := hGeval ((p ^ N : ℕ) : ℤ)
    have hq' : ((G.eval ((p ^ N : ℕ) : ℤ) : ℤ) : ℚ) - ((G.eval 0 : ℤ) : ℚ) = (p : ℚ) ^ N * q := by
      have h := congrArg (Int.cast : ℤ → ℚ) hq
      push_cast at h
      simpa using h
    push_cast at h1 hb hq' ⊢
    rw [pow_succ]
    linear_combination (2 : ℚ) ^ s * hb - h0 - h1 + hq'
