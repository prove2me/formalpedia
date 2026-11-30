-- Prove2me | solution 1 for GlobalTheory.finsum_padicValNat_mul_log_eq_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:25.937096+00:00
-- url     : https://prove2.me/submissions/ff3bcd8e-9be7-44a5-94b9-c487ba6d5f5a

import Mathlib
import Definitions.hex_19.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ m : ℕ, m ≠ 0 → (Function.support fun p : ℕ => if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0).Finite ∧ ∑ᶠ p : ℕ, (if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0) = Real.log m := by
  intro m hm
  have hsupp : (Function.support fun p : ℕ => if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0) ⊆ (m.primeFactors : Set ℕ) := by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    by_cases hpp : p.Prime
    · rw [if_pos hpp] at hp
      have h0 : padicValNat p m ≠ 0 := by
        intro h; apply hp; simp [h]
      have hdvd : p ∣ m := by
        by_contra hnd
        exact h0 (padicValNat.eq_zero_of_not_dvd hnd)
      simp only [Finset.mem_coe, Nat.mem_primeFactors]
      exact ⟨hpp, hdvd, hm⟩
    · exact absurd (if_neg hpp) hp
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Real.log_nat_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [if_pos hpp, Nat.factorization_def m hpp]
end GlobalTheory
