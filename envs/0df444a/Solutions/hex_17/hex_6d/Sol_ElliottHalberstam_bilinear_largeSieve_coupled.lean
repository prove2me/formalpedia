-- Prove2me | solution 1 for ElliottHalberstam.bilinear_largeSieve_coupled
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:07.77948+00:00
-- url     : https://prove2.me/submissions/b55f7639-ca53-4d00-b630-2b7e3ddc648f

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_da.hex_da.Thm_ElliottHalberstam_norm_coupled_le
import Theorems.hex_77.hex_92.Thm_ElliottHalberstam_sum_weighted_comm
import Theorems.hex_4a.hex_d8.Thm_ElliottHalberstam_bilinear_largeSieve_dominated

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) [NeZero P] (a b : ℕ → ℂ)
    (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a d * χ (d : ZMod q) *
            ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖ ≤
      decoupleConst P * (√(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2))) := by
  set L : ℝ := √(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
    (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2)) with hL
  set c : ZMod P → ℝ := fun t ↦ ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t ↦ by positivity
  -- the twisted coefficients
  set a0 : ℕ → ℂ := fun d ↦ a d * (((K d + 1 : ℕ) : ℂ) / P) with ha0
  set at' : ZMod P → ℕ → ℂ := fun t d ↦
    a d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P))) with hat
  set bt : ZMod P → ℕ → ℂ := fun t k ↦ b k * ZMod.stdAddChar (t * (k : ZMod P)) with hbt
  set F : (ℕ → ℂ) → (ℕ → ℂ) → ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun a' b' q χ ↦
    ‖∑ d ∈ range D, a' d * χ (d : ZMod q)‖ * ‖∑ k ∈ range P, b' k * χ (k : ZMod q)‖ with hF
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have ha0le : ∀ d, ‖a0 d‖ ≤ ‖a d‖ := fun d ↦ by
    rw [ha0, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    refine mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hP).2 ?_)
    exact_mod_cast hK d
  have hatle : ∀ t d, ‖at' t d‖ ≤ ‖a d‖ := fun t d ↦ by
    rw [hat, norm_mul, norm_stdAddChar, mul_one]
  have hbtle : ∀ t k, ‖bt t k‖ ≤ ‖b k‖ := fun t k ↦ by
    rw [hbt, norm_mul, norm_stdAddChar, mul_one]
  have hG : ∀ a' b' : ℕ → ℂ, (∀ d, ‖a' d‖ ≤ ‖a d‖) → (∀ k, ‖b' k‖ ≤ ‖b k‖) →
      ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F a' b' q χ ≤ L :=
    fun a' b' h1 h2 ↦ bilinear_largeSieve_dominated hQ D P a b a' b' h1 h2
  -- the bound for one character
  have hχ : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ d ∈ range D, a d * χ (d : ZMod q) * ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖ ≤
        F a0 b q χ + ∑ t ∈ univ.erase (0 : ZMod P),
          c t * (F a (bt t) q χ + F (at' t) (bt t) q χ) := by
    intro q χ
    refine (norm_coupled_le (fun d ↦ a d * χ (d : ZMod q)) (fun k ↦ b k * χ (k : ZMod q))
      D K hK).trans (le_of_eq ?_)
    simp only [hF, ha0, hat, hbt, hc]
    congr 1
    · congr 2
      exact sum_congr rfl fun d _ ↦ by ring
    · refine sum_congr rfl fun t _ ↦ ?_
      congr 2
      · congr 2
        exact sum_congr rfl fun k _ ↦ by ring
      · congr 1
        · congr 1
          exact sum_congr rfl fun d _ ↦ by ring
        · congr 1
          exact sum_congr rfl fun k _ ↦ by ring
  calc ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a d * χ (d : ZMod q) *
            ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖
      ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            (F a0 b q χ + ∑ t ∈ univ.erase (0 : ZMod P),
              c t * (F a (bt t) q χ + F (at' t) (bt t) q χ)) :=
        sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ hχ q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
            ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F a0 b q χ +
          ∑ t ∈ univ.erase (0 : ZMod P), c t *
            ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
              ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
                (F a (bt t) q χ + F (at' t) (bt t) q χ) := by
        rw [← sum_weighted_comm (Icc 1 Q) (univ.erase (0 : ZMod P))
          (fun q ↦ (q : ℝ) / q.totient) c
          (fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive))
          (fun t q χ ↦ F a (bt t) q χ + F (at' t) (bt t) q χ), ← sum_add_distrib]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← mul_add, ← sum_add_distrib]
    _ ≤ L + ∑ t ∈ univ.erase (0 : ZMod P), c t * (L + L) := by
        refine add_le_add (hG a0 b ha0le fun _ ↦ le_rfl) (sum_le_sum fun t _ ↦ ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hc0 t)
        simp_rw [sum_add_distrib, mul_add]
        rw [sum_add_distrib]
        exact add_le_add (hG a (bt t) (fun _ ↦ le_rfl) (hbtle t))
          (hG (at' t) (bt t) (hatle t) (hbtle t))
    _ = decoupleConst P * L := by
        rw [decoupleConst, ← sum_mul]
        ring
