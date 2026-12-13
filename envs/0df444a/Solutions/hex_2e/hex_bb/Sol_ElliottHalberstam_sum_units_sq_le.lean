-- Prove2me | solution 1 for ElliottHalberstam.sum_units_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:59:24.018893+00:00
-- url     : https://prove2.me/submissions/491f2f29-6bc4-47b2-ac12-c548d1517200

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_e7.hex_39.Thm_ElliottHalberstam_norm_psiChar_sub_primitive_le
import Theorems.hex_05.hex_fc.Thm_ElliottHalberstam_norm_psiChar_one_sub_le
import Theorems.hex_d5.hex_90.Thm_ElliottHalberstam_sum_units_sq_eq

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {q : ℕ} [NeZero q] (x : ℝ) :
    ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * ((q.totient : ℝ))⁻¹ *
          ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
            ‖psiChar x χ.primitiveCharacter‖ ^ 2 +
        2 * (∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n) ^ 2 := by
  classical
  set T := ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hcard : (((univ.erase (1 : DirichletCharacter ℂ q)).card : ℕ) : ℝ) + 1 = q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (NeZero.pos q)
    push_cast [Nat.cast_sub this]
    ring
  have h1 : ‖bdhCoeff x (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤ T ^ 2 := by
    have := norm_psiChar_one_sub_le q x
    rw [bdhCoeff, if_pos rfl]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h2 : ∀ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
      ‖bdhCoeff x χ‖ ^ 2 ≤ 2 * ‖psiChar x χ.primitiveCharacter‖ ^ 2 + 2 * T ^ 2 := by
    intro χ hχ
    rw [bdhCoeff, if_neg (mem_erase.1 hχ).1, sub_zero]
    have h := norm_psiChar_sub_primitive_le χ x
    have h' : ‖psiChar x χ‖ ≤ ‖psiChar x χ.primitiveCharacter‖ + T := by
      have := norm_sub_norm_le (psiChar x χ) (psiChar x χ.primitiveCharacter)
      linarith
    nlinarith [norm_nonneg (psiChar x χ), norm_nonneg (psiChar x χ.primitiveCharacter),
      sq_nonneg (‖psiChar x χ.primitiveCharacter‖ - T)]
  have key : (q.totient : ℝ) *
      ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
        ‖psiChar x χ.primitiveCharacter‖ ^ 2 + (q.totient : ℝ) * (2 * T ^ 2) := by
    rw [sum_units_sq_eq, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))]
    have h3 := sum_le_sum h2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h3
    have e : (q.totient : ℝ) * (2 * T ^ 2) =
        ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * (2 * T ^ 2) + 2 * T ^ 2 := by
      rw [← hcard]; ring
    nlinarith [sq_nonneg T]
  have : ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      ((q.totient : ℝ))⁻¹ * (2 * ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
        ‖psiChar x χ.primitiveCharacter‖ ^ 2 + (q.totient : ℝ) * (2 * T ^ 2)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hφ, mul_comm]; exact key
  rw [mul_add, inv_mul_cancel_left₀ hφ.ne'] at this
  linarith
