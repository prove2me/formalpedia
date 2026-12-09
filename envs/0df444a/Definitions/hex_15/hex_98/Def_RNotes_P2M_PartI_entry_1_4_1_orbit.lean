-- Prove2me | Definitions.hex_15.hex_98.Def_RNotes_P2M_PartI_entry_1_4_1_orbit
-- name    : RNotes_P2M_PartI_entry_1_4_1_orbit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:48:08.694208+00:00
-- url     : https://prove2.me/theorems/15982f46-3560-5976-884b-261c65df6516
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_4_1_orbit
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_4_1_orbit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_4_1_orbit of the rnote repository at 91815bf1.

import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Definitions.hex_0b.hex_c8.Def_RNotes_P2M_PartI_lemma_1_2_4_p01_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter
open RNotes
open scoped Topology

/-!
# Orbit products for Entry 1.4.1

The products of `E(ζ^j x)` and `Qb(ζ^j x)` over a complete orbit of fifth roots
of unity, evaluated by the mixed q-Pochhammer rotation formula.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.P2M.PartI.Lemma124

/-- The product of `E(ζ^j x)` over the orbit is `M * E(q)^5`, with
`q = x^5` and `M = E(q)/E(q^5)`. -/
theorem prod_E_orbit (x : ℂ) (hx : ‖x‖ < 1) :
    (∏ j : Fin 5, RNotes.eulerFunction (zeta^(j:ℕ) * x)) =
      (RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5)) * RNotes.eulerFunction (x^5)^5 := by
  have hx5 : ‖x^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  let A1 := RNotes.qPochhammerInfinity (x^5) ((x^5)^5)
  let A2 := RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5)
  let A3 := RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5)
  let A4 := RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5)
  have hmix := qpoch_mixed_evaluated zeta x x 5 (by norm_num) zeta_primitive hx 1 1
  have hL : (∏ j : Fin 5, RNotes.eulerFunction (zeta^(j:ℕ) * x)) =
      ∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j.val*1)*x) (zeta^(j.val*1)*x) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [RNotes.eulerFunction, mul_one]
  have hR : (∏ t : Fin 5,
        (if (1+1*t.val) % 5 = 0 then (RNotes.qPochhammerInfinity (x*x^t.val) (x^5))^5
         else RNotes.qPochhammerInfinity ((x*x^t.val)^5) (x^(5*5)))) =
      A1 * A2 * A3 * A4 * (RNotes.eulerFunction (x^5))^5 := by
    rw [Fin.prod_univ_eq_prod_range (fun t : ℕ =>
      if (1+1*t) % 5 = 0 then (RNotes.qPochhammerInfinity (x*x^t) (x^5))^5
       else RNotes.qPochhammerInfinity ((x*x^t)^5) (x^(5*5)))]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Finset.prod_range_zero, one_mul]
    have hf0 : (if (1+1*0) % 5 = 0 then (RNotes.qPochhammerInfinity (x*x^0) (x^5))^5
        else RNotes.qPochhammerInfinity ((x*x^0)^5) (x^(5*5))) = A1 := by
      rw [if_neg (by norm_num)]
      dsimp only [A1]
      congr 1
      · ring
      · rw [← pow_mul]
    have hf1 : (if (1+1*1) % 5 = 0 then (RNotes.qPochhammerInfinity (x*x^1) (x^5))^5
        else RNotes.qPochhammerInfinity ((x*x^1)^5) (x^(5*5))) = A2 := by
      rw [if_neg (by norm_num)]
      dsimp only [A2]
      congr 1
      · ring
      · rw [← pow_mul]
    have hf2 : (if (1+1*2) % 5 = 0 then (RNotes.qPochhammerInfinity (x*x^2) (x^5))^5
        else RNotes.qPochhammerInfinity ((x*x^2)^5) (x^(5*5))) = A3 := by
      rw [if_neg (by norm_num)]
      dsimp only [A3]
      congr 1
      · ring
      · rw [← pow_mul]
    have hf3 : (if (1+1*3) % 5 = 0 then (RNotes.qPochhammerInfinity (x*x^3) (x^5))^5
        else RNotes.qPochhammerInfinity ((x*x^3)^5) (x^(5*5))) = A4 := by
      rw [if_neg (by norm_num)]
      dsimp only [A4]
      congr 1
      · ring
      · rw [← pow_mul]
    have hf4 : (if True then (RNotes.qPochhammerInfinity (x*x^4) (x^5))^5
        else RNotes.qPochhammerInfinity ((x*x^4)^5) (x^(5*5))) =
        (RNotes.eulerFunction (x^5))^5 := by
      rw [if_true]
      rw [RNotes.eulerFunction]
      congr 1
      ring
    rw [hf0, hf1, hf2, hf3, hf4]
  have hA : A1 * A2 * A3 * A4 = RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5) := by
    have hdis := qpoch_p_dissection (x^5) (x^5) 5 (by norm_num) hx5
    rw [← RNotes.eulerFunction] at hdis
    rw [hdis]
    rw [Fin.prod_univ_eq_prod_range (fun t : ℕ =>
      RNotes.qPochhammerInfinity (x^5*(x^5)^t) ((x^5)^5))]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Finset.prod_range_zero, one_mul]
    have hg0 : RNotes.qPochhammerInfinity (x^5*(x^5)^0) ((x^5)^5) = A1 := by
      dsimp only [A1]; congr 1; ring
    have hg1 : RNotes.qPochhammerInfinity (x^5*(x^5)^1) ((x^5)^5) = A2 := by
      dsimp only [A2]; congr 1; ring
    have hg2 : RNotes.qPochhammerInfinity (x^5*(x^5)^2) ((x^5)^5) = A3 := by
      dsimp only [A3]; congr 1; ring
    have hg3 : RNotes.qPochhammerInfinity (x^5*(x^5)^3) ((x^5)^5) = A4 := by
      dsimp only [A4]; congr 1; ring
    have hg4 : RNotes.qPochhammerInfinity (x^5*(x^5)^4) ((x^5)^5) = RNotes.eulerFunction ((x^5)^5) := by
      rw [RNotes.eulerFunction]
      congr 1
      ring
    rw [hg0, hg1, hg2, hg3, hg4]
    have hx25 : ‖(x^5)^5‖ < 1 := by
      rw [norm_pow, norm_pow, ← pow_mul]
      exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
    have hE5ne : RNotes.eulerFunction ((x^5)^5) ≠ 0 := by
      rw [RNotes.eulerFunction]
      apply RNotes.qPochhammerInfinity_ne_zero
      · exact hx25
      · intro n h
        have hw : ‖(x^5)^5 * ((x^5)^5)^n‖ < 1 := by
          have hpow : ‖((x^5)^5)^n‖ ≤ 1 := by
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) hx25.le
          calc ‖(x^5)^5 * ((x^5)^5)^n‖ = ‖(x^5)^5‖ * ‖((x^5)^5)^n‖ := norm_mul _ _
            _ ≤ ‖(x^5)^5‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ = ‖(x^5)^5‖ := mul_one _
            _ < 1 := hx25
        have hne : 1 - (x^5)^5 * ((x^5)^5)^n ≠ 0 := by
          intro hz
          have hlow : 1 - ‖(x^5)^5 * ((x^5)^5)^n‖ ≤
              ‖1 - (x^5)^5 * ((x^5)^5)^n‖ := by
            have := norm_sub_norm_le (1:ℂ) ((x^5)^5 * ((x^5)^5)^n)
            rw [norm_one] at this
            exact this
          rw [hz, norm_zero] at hlow
          linarith
        exact hne (by simpa [RNotes.qPochhammerFactor, sub_eq_add_neg] using h)
    rw [mul_div_cancel_right₀ _ hE5ne]
  rw [hL, hmix, hR, hA]


/-- The mixed rotation product, for a parameter `ζ^k * x`. -/
theorem prod_mixed_rot (k : ℕ) (x : ℂ) (hx : ‖x‖ < 1) :
    (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j:ℕ) * (zeta^k * x)) (zeta^(j:ℕ) * x)) =
      RNotes.qPochhammerInfinity (x^5) ((x^5)^5) *
      RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5) *
      RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5) *
      RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5) *
      (RNotes.qPochhammerInfinity (zeta^k * x^5) (x^5))^5 := by
  have hmix := qpoch_mixed_evaluated zeta (zeta^k * x) x 5 (by norm_num) zeta_primitive hx 1 1
  have hL : (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j:ℕ) * (zeta^k * x)) (zeta^(j:ℕ) * x)) =
      ∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j.val*1) * (zeta^k * x)) (zeta^(j.val*1) * x) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [mul_one]
  rw [hL, hmix]
  rw [Fin.prod_univ_eq_prod_range (fun t : ℕ =>
    if (1+1*t) % 5 = 0 then (RNotes.qPochhammerInfinity ((zeta^k * x) * x^t) (x^5))^5
     else RNotes.qPochhammerInfinity (((zeta^k * x) * x^t)^5) (x^(5*5)))]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  simp only [Finset.prod_range_zero, one_mul]
  have hzk (t : ℕ) : ((zeta^k * x) * x^t)^5 = x^(5*(t+1)) := by
    have hz5k : zeta^(5*k) = 1 := zeta_pow_eq_one_of_dvd ⟨k, rfl⟩
    rw [mul_pow, mul_pow, ← pow_mul, show k*5 = 5*k by ring, hz5k, one_mul, pow_mul]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hf0 : (if (1+1*0) % 5 = 0 then (RNotes.qPochhammerInfinity ((zeta^k*x) * x^0) (x^5))^5
      else RNotes.qPochhammerInfinity (((zeta^k*x) * x^0)^5) (x^(5*5))) =
      RNotes.qPochhammerInfinity (x^5) ((x^5)^5) := by
    rw [if_neg (by norm_num), hzk 0]
    rw [show 5*(0+1) = 5 by norm_num, ← pow_mul]
  have hf1 : (if (1+1*1) % 5 = 0 then (RNotes.qPochhammerInfinity ((zeta^k*x) * x^1) (x^5))^5
      else RNotes.qPochhammerInfinity (((zeta^k*x) * x^1)^5) (x^(5*5))) =
      RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5) := by
    rw [if_neg (by norm_num), hzk 1]
    rw [← pow_mul, ← pow_mul]
  have hf2 : (if (1+1*2) % 5 = 0 then (RNotes.qPochhammerInfinity ((zeta^k*x) * x^2) (x^5))^5
      else RNotes.qPochhammerInfinity (((zeta^k*x) * x^2)^5) (x^(5*5))) =
      RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5) := by
    rw [if_neg (by norm_num), hzk 2]
    rw [← pow_mul, ← pow_mul]
  have hf3 : (if (1+1*3) % 5 = 0 then (RNotes.qPochhammerInfinity ((zeta^k*x) * x^3) (x^5))^5
      else RNotes.qPochhammerInfinity (((zeta^k*x) * x^3)^5) (x^(5*5))) =
      RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5) := by
    rw [if_neg (by norm_num), hzk 3]
    rw [← pow_mul, ← pow_mul]
  have hf4 : (if True then (RNotes.qPochhammerInfinity ((zeta^k*x) * x^4) (x^5))^5
      else RNotes.qPochhammerInfinity (((zeta^k*x) * x^4)^5) (x^(5*5))) =
      (RNotes.qPochhammerInfinity (zeta^k * x^5) (x^5))^5 := by
    rw [if_true]
    congr 1
    ring_nf
  rw [hf0, hf1, hf2, hf3, hf4]

/-- The product of the four `A_i` is `E(q)/E(q^5)` with `q = x^5`. -/
theorem A_prod_eq (x : ℂ) (hx : ‖x‖ < 1) :
    RNotes.qPochhammerInfinity (x^5) ((x^5)^5) *
    RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5) *
    RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5) *
    RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5) =
      RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5) := by
  have hx5 : ‖x^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  let A1 := RNotes.qPochhammerInfinity (x^5) ((x^5)^5)
  let A2 := RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5)
  let A3 := RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5)
  let A4 := RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5)
  have hdis := qpoch_p_dissection (x^5) (x^5) 5 (by norm_num) hx5
  rw [← RNotes.eulerFunction] at hdis
  rw [hdis]
  rw [Fin.prod_univ_eq_prod_range (fun t : ℕ =>
    RNotes.qPochhammerInfinity (x^5*(x^5)^t) ((x^5)^5))]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  simp only [Finset.prod_range_zero, one_mul]
  have hg0 : RNotes.qPochhammerInfinity (x^5*(x^5)^0) ((x^5)^5) = A1 := by
    dsimp only [A1]; congr 1; ring
  have hg1 : RNotes.qPochhammerInfinity (x^5*(x^5)^1) ((x^5)^5) = A2 := by
    dsimp only [A2]; congr 1; ring
  have hg2 : RNotes.qPochhammerInfinity (x^5*(x^5)^2) ((x^5)^5) = A3 := by
    dsimp only [A3]; congr 1; ring
  have hg3 : RNotes.qPochhammerInfinity (x^5*(x^5)^3) ((x^5)^5) = A4 := by
    dsimp only [A4]; congr 1; ring
  have hg4 : RNotes.qPochhammerInfinity (x^5*(x^5)^4) ((x^5)^5) = RNotes.eulerFunction ((x^5)^5) := by
    rw [RNotes.eulerFunction]
    congr 1
    ring
  rw [hg0, hg1, hg2, hg3, hg4]
  have hx25 : ‖(x^5)^5‖ < 1 := by
    rw [norm_pow, norm_pow, ← pow_mul]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hE5ne : RNotes.eulerFunction ((x^5)^5) ≠ 0 := by
    rw [RNotes.eulerFunction]
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hx25
    · intro n h
      have hw : ‖(x^5)^5 * ((x^5)^5)^n‖ < 1 := by
        have hpow : ‖((x^5)^5)^n‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hx25.le
        calc ‖(x^5)^5 * ((x^5)^5)^n‖ = ‖(x^5)^5‖ * ‖((x^5)^5)^n‖ := norm_mul _ _
          _ ≤ ‖(x^5)^5‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖(x^5)^5‖ := mul_one _
          _ < 1 := hx25
      have hne : 1 - (x^5)^5 * ((x^5)^5)^n ≠ 0 := by
        intro hz
        have hlow : 1 - ‖(x^5)^5 * ((x^5)^5)^n‖ ≤
            ‖1 - (x^5)^5 * ((x^5)^5)^n‖ := by
          have := norm_sub_norm_le (1:ℂ) ((x^5)^5 * ((x^5)^5)^n)
          rw [norm_one] at this
          exact this
        rw [hz, norm_zero] at hlow
        linarith
      exact hne (by simpa [RNotes.qPochhammerFactor, sub_eq_add_neg] using h)
  dsimp only [A1, A2, A3, A4]
  rw [mul_div_cancel_right₀ _ hE5ne]

/-- The product of `Qb(ζ^j x)` over the orbit is `M^2 * Qb(q)^5`, with
`q = x^5` and `M = E(q)/E(q^5)`. -/
theorem prod_Qb_orbit (x : ℂ) (hx : ‖x‖ < 1) :
    (∏ j : Fin 5, ch1QuadraticProduct (zeta^(j:ℕ) * x) beta 1 1) =
      (RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5))^2 *
        (ch1QuadraticProduct (x^5) beta 1 1)^5 := by
  have hx5 : ‖x^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  let A1 := RNotes.qPochhammerInfinity (x^5) ((x^5)^5)
  let A2 := RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5)
  let A3 := RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5)
  let A4 := RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5)
  have hz (j : Fin 5) : ‖zeta^(j:ℕ) * x‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hzeta : ‖zeta‖ = 1 := Complex.norm_eq_one_of_pow_eq_one zeta_primitive.pow_eq_one (by norm_num)
    rw [hzeta, one_pow, one_mul]
    exact hx
  have hQ : (∏ j : Fin 5, ch1QuadraticProduct (zeta^(j:ℕ) * x) beta 1 1) =
      ∏ j : Fin 5, (RNotes.qPochhammerInfinity (zeta^2 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x) *
        RNotes.qPochhammerInfinity (zeta^3 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x)) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Qb_eq _ (hz j)]
  rw [hQ, Finset.prod_mul_distrib]
  have hP2 : (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^2 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x)) =
      A1 * A2 * A3 * A4 * (RNotes.qPochhammerInfinity (zeta^2 * x^5) (x^5))^5 := by
    have h := prod_mixed_rot 2 x hx
    rw [show (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^2 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x))
        = ∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j:ℕ) * (zeta^2 * x)) (zeta^(j:ℕ) * x) by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show zeta^2 * (zeta^(j:ℕ) * x) = zeta^(j:ℕ) * (zeta^2 * x) by ring]]
    exact h
  have hP3 : (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^3 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x)) =
      A1 * A2 * A3 * A4 * (RNotes.qPochhammerInfinity (zeta^3 * x^5) (x^5))^5 := by
    have h := prod_mixed_rot 3 x hx
    rw [show (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^3 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x))
        = ∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j:ℕ) * (zeta^3 * x)) (zeta^(j:ℕ) * x) by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show zeta^3 * (zeta^(j:ℕ) * x) = zeta^(j:ℕ) * (zeta^3 * x) by ring]]
    exact h
  have hB1B2 : (RNotes.qPochhammerInfinity (zeta^2 * x^5) (x^5)) *
      (RNotes.qPochhammerInfinity (zeta^3 * x^5) (x^5)) =
      ch1QuadraticProduct (x^5) beta 1 1 := by
    rw [Qb_eq (x^5) hx5]
  have hA : A1 * A2 * A3 * A4 = RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5) := by
    dsimp only [A1, A2, A3, A4]
    exact A_prod_eq x hx
  rw [hP2, hP3, hA, ← hB1B2]
  ring

/-- The theta product `f(-q^k, -q^(5-k))` is `A_k * A_{5-k} * E(q^5)`. -/
theorem theta_product_q (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) (hk : k ≤ 5) :
    ramanujanTheta (-(q^k)) (-(q^(5-k))) =
      qPochhammerInfinity (q^k) (q^5) * qPochhammerInfinity (q^(5-k)) (q^5) *
        RNotes.eulerFunction (q^5) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ha : -(q^k) ≠ 0 := by
    rw [neg_ne_zero]; exact pow_ne_zero k hq0
  have hb : -(q^(5-k)) ≠ 0 := by
    rw [neg_ne_zero]; exact pow_ne_zero (5-k) hq0
  have hab : ‖(-(q^k)) * (-(q^(5-k)))‖ < 1 := by
    have hmul : -(q^k) * (-(q^(5-k))) = q^5 := by
      rw [show -(q^k) * (-(q^(5-k))) = q^k * q^(5-k) by ring, ← pow_add]
      congr 1; omega
    rw [hmul]
    exact hq5
  rw [RNotes.ramanujanTheta_eq_thetaProduct _ _ ha hb hab, RNotes.ramanujanThetaProduct]
  simp only [neg_neg]
  have hmul : -(q^k) * (-(q^(5-k))) = q^5 := by
    rw [show -(q^k) * (-(q^(5-k))) = q^k * q^(5-k) by ring, ← pow_add]
    congr 1; omega
  rw [hmul]
  rw [RNotes.eulerFunction]


end RamanujanLostNotebook.PartI


