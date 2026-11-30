-- Prove2me | solution 1 for FoundationsML.ModelSelection.rademacher_complexity_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:05:31.361702+00:00
-- url     : https://prove2.me/submissions/fc7c017d-e0d0-4a06-accb-d63e6e0c4bc7

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection.RSAux
open FoundationsML.ModelSelection

lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_lin_eq_zero {X : Type*} {m : ℕ} (S : Fin m → X) (g : X → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero]

end FoundationsML.ModelSelection.RSAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.RSAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) (m : ℕ) (g : X → ℝ) :
    RademacherComplexity D {g} m = 0 := by
  unfold RademacherComplexity EmpiricalRademacherComplexity
  simp only [Set.image_singleton, csSup_singleton]
  simp_rw [sum_lin_eq_zero, mul_zero, integral_zero]
