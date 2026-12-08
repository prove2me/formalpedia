-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.factorial_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T03:36:43.488485+00:00
-- url     : https://prove2.me/submissions/d0e85af3-c9da-4a10-a14a-0a96c5a03aa0

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic
open Finset
theorem solution (m k : ℕ) :
    ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
      ∏ i : Fin m, (1:ℚ)/(f i).factorial =
      (m:ℚ)^k/(k.factorial:ℚ) := by
  classical
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin m)) k
  have hm := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin m)) (fun _ => (1:ℚ)) k
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    one_pow,Finset.prod_const_one,mul_one] at hm
  calc
    _ = ∑ f ∈ S, (Nat.multinomial Finset.univ f : ℚ)/(k.factorial:ℚ) := by
      apply Finset.sum_congr rfl
      intro f hf
      have hs : ∑ i : Fin m, f i = k := (Finset.mem_piAntidiag.mp hf).1
      have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin m)) f
      rw [hs] at hnat
      have hcast : (∏ i : Fin m, ((f i).factorial : ℚ)) * (Nat.multinomial Finset.univ f : ℚ) = (k.factorial:ℚ) := by
        exact_mod_cast hnat
      rw [Finset.prod_div_distrib,Finset.prod_const_one]
      have hpos : (∏ i : Fin m, ((f i).factorial : ℚ)) ≠ 0 := by positivity
      have hk : (k.factorial:ℚ) ≠ 0 := by positivity
      field_simp
      simpa [mul_comm] using hcast.symm
    _ = _ := by
      rw [←Finset.sum_div]
      congr 1
      exact hm.symm
