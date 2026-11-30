-- Prove2me | solution 1 for Polynomial.coeff_sub_comp_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:41:34.235439+00:00
-- url     : https://prove2.me/submissions/5edc8a9a-fff3-45b3-97ba-43b9871c08a0

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Theorems.hex_37.hex_e4.Thm_P2M_Polynomial_coeff_X_sub_C_pow__d0a7a71de5e6

set_option autoImplicit true
open Polynomial
open Filter
namespace Polynomial
theorem _root_.solution {p : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n + 1) (e : ℚ) :
    (p - p.comp (X - C e)).coeff n = (n + 1) * e * p.coeff (n + 1) := by
  have key : ∀ i ∈ Finset.range (n + 2),
      (C (p.coeff i) * X ^ i - (C (p.coeff i) * X ^ i).comp (X - C e)).coeff n =
        if i = n + 1 then (n + 1) * e * p.coeff (n + 1) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_comp, C_comp, X_pow_comp, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow,
      coeff_X_sub_C_pow']
    rcases lt_trichotomy i n with hlt | rfl | hgt
    · rw [if_neg hlt.ne', if_neg (by omega), Nat.choose_eq_zero_of_lt hlt]
      simp
    · simp
    · have hi' : i = n + 1 := by omega
      subst hi'
      rw [if_pos rfl, if_neg (by omega), Nat.add_sub_cancel_left, Nat.choose_succ_self_right]
      push_cast
      ring
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [← coe_compRingHom_apply, map_sum, ← Finset.sum_sub_distrib, finsetSum_coeff]
  simp only [coe_compRingHom_apply]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' (Finset.range (n + 2)) (n + 1),
    if_pos (Finset.mem_range.mpr (by omega))]
end Polynomial
