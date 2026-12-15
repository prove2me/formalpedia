-- Prove2me | solution 1 for DuanEP.Pure.joint_state_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:19:49.514394+00:00
-- url     : https://prove2.me/submissions/f90f06a4-192d-4551-a385-f55f7c5ff9ca

import Mathlib
import Definitions.hex_60.hex_00.Def_DuanEP_Pure_jointCoeff
import Definitions.hex_a8.hex_16.Def_DuanEP_Pure_outcomeState

open Nat

namespace DuanEP.Pure

lemma card_adt (m j : ℕ) : (Finset.Nat.antidiagonalTuple m j).card = (j + m - 1).choose j := by
  classical
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin m))) j
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.add_comm j m, ← h]
  symm
  apply Finset.card_bij (fun (f : Fin m →₀ ℕ) _ => (⇑f : Fin m → ℕ))
  · intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    rw [Finset.Nat.mem_antidiagonalTuple]
    simpa [Finsupp.sum_fintype] using hf.1
  · intro f _ g _ h
    exact DFunLike.coe_injective h
  · intro b hb
    rw [Finset.Nat.mem_antidiagonalTuple] at hb
    refine ⟨Finsupp.equivFunOnFinite.symm b, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa [Finsupp.sum_fintype] using hb

lemma fCount_pos (m j : ℕ) (hm : 1 ≤ m) : 0 < fCount m j :=
  by unfold fCount; exact Nat.choose_pos (by omega)


end DuanEP.Pure

open DuanEP.Pure

theorem solution (m : ℕ) (hm : 1 ≤ m) (r : ℝ) :
    (∀ p : (Fin m → ℕ) × (Fin m → ℕ),
      HasSum (fun j : ℕ => (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ j *
          Real.sqrt (fCount m j) : ℝ) : ℂ) * outcomeState m j p) (jointCoeff m r p)) ∧
    (∀ j : ℕ, HasSum (fun p : (Fin m → ℕ) × (Fin m → ℕ) => ‖outcomeState m j p‖ ^ 2) 1) ∧
    (∀ j : ℕ, (Finset.Nat.antidiagonalTuple m j).card = fCount m j ∧
      (fCount m j : ℝ) = ((j + m - 1)! : ℝ) / ((j ! : ℝ) * ((m - 1)! : ℝ))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      have hJ : jointCoeff m r (a, a) =
          (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ (totalNumber a) : ℝ) : ℂ) := by
        simp only [jointCoeff, pairCoeff, if_true]
        rw [Finset.prod_congr rfl (fun i _ => ?_ : ∀ i ∈ Finset.univ, _ = ((Real.sqrt (1 - Real.tanh r ^ 2) * Real.tanh r ^ (a i) : ℝ) : ℂ))]
        · rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
          rfl
        · rfl
      rw [hJ]
      have hpos := fCount_pos m (totalNumber a) hm
      have hs : (0:ℝ) < Real.sqrt (fCount m (totalNumber a)) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
      have hv : (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ (totalNumber a) *
          Real.sqrt (fCount m (totalNumber a)) : ℝ) : ℂ) * outcomeState m (totalNumber a) (a, a) =
          (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ (totalNumber a) : ℝ) : ℂ) := by
        simp only [outcomeState, true_and, if_true]
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp
      rw [← hv]
      apply hasSum_single (totalNumber a)
      intro j hj
      have : outcomeState m j (a, a) = 0 := by
        simp [outcomeState, Ne.symm hj]
      simp [this]
    · have hJ : jointCoeff m r (a, b) = 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [pairCoeff, hi]
      rw [hJ]
      have : ∀ j, outcomeState m j (a, b) = 0 := by
        intro j; simp [outcomeState, hab]
      simp [this]
  · intro j
    have hm' := fCount_pos m j hm
    have key : ∀ p : (Fin m → ℕ) × (Fin m → ℕ),
        p ∉ (Finset.Nat.antidiagonalTuple m j).image (fun a => (a, a)) →
        ‖outcomeState m j p‖ ^ 2 = 0 := by
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_image, not_exists, not_and] at hp
      have : outcomeState m j (a, b) = 0 := by
        by_cases hab : a = b
        · subst hab
          by_cases h : totalNumber a = j
          · exact absurd (Finset.Nat.mem_antidiagonalTuple.2 h) (fun hh => hp a hh rfl)
          · simp [outcomeState, h]
        · simp [outcomeState, hab]
      simp [this]
    have := (hasSum_sum_of_ne_finset_zero key : HasSum (fun p : (Fin m → ℕ) × (Fin m → ℕ) => ‖outcomeState m j p‖ ^ 2) (∑ p ∈ (Finset.Nat.antidiagonalTuple m j).image (fun a => (a, a)), ‖outcomeState m j p‖ ^ 2))
    convert this using 1
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
    have : ∀ a ∈ Finset.Nat.antidiagonalTuple m j, ‖outcomeState m j (a, a)‖ ^ 2 = ((fCount m j : ℝ))⁻¹ := by
      intro a ha
      rw [Finset.Nat.mem_antidiagonalTuple] at ha
      have : totalNumber a = j := ha
      simp only [outcomeState, true_and, this, if_true]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_adt, nsmul_eq_mul]
    have : (((j + m - 1).choose j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    show _ = _
    unfold fCount
    field_simp
  · intro j
    refine ⟨card_adt m j, ?_⟩
    have h := Nat.choose_mul_factorial_mul_factorial (n := j + m - 1) (k := j) (by omega)
    have e : j + m - 1 - j = m - 1 := by omega
    rw [e] at h
    have h2 : ((j + m - 1)! : ℝ) = ((j + m - 1).choose j : ℝ) * ((j ! : ℝ) * ((m - 1)! : ℝ)) := by
      rw [← mul_assoc]; exact_mod_cast h.symm
    rw [h2]
    have : (j ! : ℝ) * ((m - 1)! : ℝ) ≠ 0 := by positivity
    unfold fCount
    field_simp
