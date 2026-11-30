-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.pow_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:23.183158+00:00
-- url     : https://prove2.me/submissions/27f276b3-340f-41e0-ae7b-da1a956f1996

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_c5.hex_10.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_coprime
import Theorems.hex_97.hex_57.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_prime_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
private theorem withTop_rat_zero_lt_one : (0 : WithTop ℚ) < 1 := by
  first
  | exact WithTop.coe_lt_coe.mpr zero_lt_one
  | exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
  | simp
  | decide
private theorem exists_eq_prime_pow_mul_not_dvd' (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) :
    ∃ a m : ℕ, ¬ p ∣ m ∧ k = p ^ a * m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hdvd : p ∣ k
    · obtain ⟨j, hj⟩ := hdvd
      have hjpos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0, mul_zero] at hj; omega
        · exact h0
      have hjlt : j < k := by
        have h2 := hp.two_le
        rw [hj]; nlinarith
      obtain ⟨a, m, hm, hjm⟩ := ih j hjlt hjpos
      exact ⟨a + 1, m, hm, by rw [hj, hjm]; ring⟩
    · exact ⟨0, k, hdvd, by simp⟩
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (u : LL)
    (hu : v (u - 1) = 1) (k : ℕ) (hk : 0 < k) : u ^ k ≠ 1 := by
  obtain ⟨a, m, hm, hkm⟩ := exists_eq_prime_pow_mul_not_dvd' p hp k hk
  have hvp' : 0 < v (p : LL) := by rw [hvp]; exact withTop_rat_zero_lt_one
  have hu' : v (u - 1) = ((1 : ℚ) : WithTop ℚ) := by
    first
    | exact hu.trans WithTop.coe_one.symm
    | (rw [hu]; rfl)
    | simp [hu]
  have h1 : v (u ^ (p ^ a) - 1) = ((1 + a : ℚ) : WithTop ℚ) :=
    v_pow_prime_pow v p hp hodd hvp u 1 le_rfl hu' a
  have h2 : 0 < v (u ^ (p ^ a) - 1) := by
    rw [h1]
    first
    | (rw [← WithTop.coe_zero, WithTop.coe_lt_coe]; positivity)
    | exact_mod_cast (by positivity : (0 : ℚ) < 1 + a)
  have h3 : v ((u ^ (p ^ a)) ^ m - 1) = v (u ^ (p ^ a) - 1) :=
    v_pow_coprime v p hp hvp' (u ^ (p ^ a)) h2 m hm
  intro heq
  have h4 : v (u ^ k - 1) = ((1 + a : ℚ) : WithTop ℚ) := by
    rw [hkm, pow_mul, h3, h1]
  rw [heq, sub_self, AddValuation.map_zero] at h4
  exact WithTop.top_ne_coe h4
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
