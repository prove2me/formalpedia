-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.natCast_eq_zero_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:23.224654+00:00
-- url     : https://prove2.me/submissions/f6fb6dc3-817e-4cb7-8253-2e032408dc80

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_d3.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LTE_natCast_nonneg
import Theorems.hex_4a.hex_98.Thm_Formalism_MainNotions_UnusedSlot80_LTE_intCast_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
private theorem withTop_zero_lt_one : (0 : WithTop ℚ) < 1 := by
  exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hv : v (p : K) = 1) {m : ℕ}
    (hm : ¬ p ∣ m) : v (m : K) = 0 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have h1 : ((Nat.gcd p m : ℕ) : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m :=
    Nat.gcd_eq_gcd_ab p m
  rw [hcop.gcd_eq_one] at h1
  have hK : (1 : K) = (p : K) * (Nat.gcdA p m : K) + (m : K) * (Nat.gcdB p m : K) := by
    have h2 := congrArg (fun z : ℤ => (z : K)) h1
    push_cast at h2
    exact h2
  have h0 := natCast_nonneg v m
  by_contra hne
  have hpos : 0 < v (m : K) := lt_of_le_of_ne h0 (Ne.symm hne)
  have h3 : 0 < v ((p : K) * (Nat.gcdA p m : K)) := by
    rw [AddValuation.map_mul, hv]
    exact lt_of_lt_of_le withTop_zero_lt_one (le_add_of_nonneg_right (intCast_nonneg v _))
  have h4 : 0 < v ((m : K) * (Nat.gcdB p m : K)) := by
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le hpos (le_add_of_nonneg_right (intCast_nonneg v _))
  have h5 := v.map_add ((p : K) * (Nat.gcdA p m : K)) ((m : K) * (Nat.gcdB p m : K))
  rw [← hK, AddValuation.map_one] at h5
  exact absurd h5 (not_le.2 (lt_min h3 h4))
end Formalism.MainNotions.UnusedSlot80.LTE
