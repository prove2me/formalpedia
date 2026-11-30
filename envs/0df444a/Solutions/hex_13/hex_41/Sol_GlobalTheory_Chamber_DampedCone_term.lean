-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:50.214807+00:00
-- url     : https://prove2.me/submissions/4abfbf7a-1e71-4668-aba8-0856c671b406

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_Chamber_DampedCone_cone
import Theorems.hex_57.hex_ae.Thm_GlobalTheory_Chamber_DampedCone_apex_mem_aMQ
import Theorems.hex_e8.hex_e1.Thm_GlobalTheory_Chamber_DampedCone_gen_mem
import Theorems.hex_f4.hex_3b.Thm_GlobalTheory_Chamber_DampedCone_card_gen
import Theorems.hex_a2.hex_98.Thm_GlobalTheory_Chamber_DampedCone_wall_gen_zero
import Theorems.hex_43.hex_25.Thm_GlobalTheory_Chamber_DampedCone_wall_gen_pos
import Theorems.hex_24.hex_7c.Thm_GlobalTheory_Chamber_DampedCone_wall_pos_iff
import Theorems.hex_60.hex_ca.Thm_GlobalTheory_Chamber_DampedCone_det_gram_gen
import Theorems.hex_c8.hex_8d.Thm_GlobalTheory_Chamber_DampedCone_prod_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (h : IsPar P) (hSP : S ⊆ P) (hRS : R ⊆ S) (Y l m : A0 k) (hm : ∀ i, 0 < ⟪m, gen P S R i⟫_ℝ) :
    Integrable (fun H : aMQ (aP P) R => eLC l m H *
      (((-1) ^ (S \ R).card * tau P S H * tauHat S R (H - Y) : ℝ) : ℂ)) ∧
    ∫ H : aMQ (aP P) R, eLC l m H * (((-1) ^ (S \ R).card * tau P S H * tauHat S R (H - Y) : ℝ) : ℂ) =
      (-1) ^ (P \ S).card * epsOfC (P \ S) (wt S) l m * epsOfC (S \ R) (rt S) l m * eLC l m (pr S Y - pr R Y) := by
  obtain ⟨c1, c2⟩ := cone (aMQ (aP P) R) (wall P S R) (gen P S R) (pr S Y - pr R Y) l m (apex_mem_aMQ hSP hRS Y)
    (gen_mem hSP hRS) (card_gen h hSP hRS) (wall_gen_zero hSP hRS) (wall_gen_pos h hSP hRS) hm
    (fun H => eLC l m H * ((tau P S H * tauHat S R (H - Y) : ℝ) : ℂ))
    (fun H hH => by
      obtain ⟨a, b⟩ := (wall_pos_iff hSP hRS Y H).1 hH
      rw [tau, tauHat, if_pos a, if_pos b, mul_one, Complex.ofReal_one, mul_one])
    (fun H hH => by
      rcases not_and_or.1 (mt (wall_pos_iff hSP hRS Y H).2 hH) with a | a
      · rw [tau, if_neg a, zero_mul, Complex.ofReal_zero, mul_zero]
      · rw [tauHat, if_neg a, mul_zero, Complex.ofReal_zero, mul_zero])
  have hmul : ∀ H : A0 k, eLC l m H * (((-1) ^ (S \ R).card * tau P S H * tauHat S R (H - Y) : ℝ) : ℂ) =
      ((-1) ^ (S \ R).card : ℂ) * (eLC l m H * ((tau P S H * tauHat S R (H - Y) : ℝ) : ℂ)) := fun H => by
    push_cast; ring
  simp only [hmul]
  refine ⟨c1.const_mul _, ?_⟩
  rw [integral_const_mul, c2, det_gram_gen, Real.sqrt_mul (Matrix.posSemidef_gram ℝ _).det_nonneg,
    prod_gen fun x => (Complex.I * (⟪l, x⟫_ℝ : ℝ) - (⟪m, x⟫_ℝ : ℝ))⁻¹, Complex.ofReal_mul, epsOfC, epsOfC]
  have sq : ((-1 : ℂ) ^ (S \ R).card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  generalize ((-1 : ℂ) ^ (S \ R).card) = s at sq ⊢
  generalize ((√(Matrix.gram ℝ fun u : ↥(P \ S) => wt S u).det : ℝ) : ℂ) = a
  generalize ((√(Matrix.gram ℝ fun u : ↥(S \ R) => rt S u).det : ℝ) : ℂ) = b
  generalize (∏ u ∈ P \ S, (Complex.I * (⟪l, wt S u⟫_ℝ : ℝ) - (⟪m, wt S u⟫_ℝ : ℝ))⁻¹) = x
  generalize (∏ u ∈ S \ R, (Complex.I * (⟪l, rt S u⟫_ℝ : ℝ) - (⟪m, rt S u⟫_ℝ : ℝ))⁻¹) = y
  linear_combination ((-1 : ℂ) ^ (P \ S).card * a * b * x * y * eLC l m (pr S Y - pr R Y)) * sq
end GlobalTheory.Chamber.DampedCone
