-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_coprime_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:25.669556+00:00
-- url     : https://prove2.me/submissions/cd88735a-6510-4721-b82e-00cb7f9b0a56

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_b4.hex_f9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_natCast_coprime
import Theorems.hex_6c.hex_b8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_pow_sub_one_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution (l : ℕ) (hvl : v (l : LL) = 1) {y : LL} {a : WithTop ℚ} (ha : 0 < a)
    (h : v (y - 1) = a) (n : ℕ) (hn : Nat.Coprime n l) : v (y ^ n - 1) = a := by
  have e1 : y ^ n - 1 = (y - 1) * (∑ k ∈ Finset.range n, y ^ k) := by
    rw [mul_comm, geom_sum_mul]
  have e2 : (∑ k ∈ Finset.range n, y ^ k) = (n : LL) + ∑ k ∈ Finset.range n, (y ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hlt : v (n : LL) < v (∑ k ∈ Finset.range n, (y ^ k - 1)) := by
    rw [natCast_coprime v l hvl n hn]
    exact lt_of_lt_of_le ha (AddValuation.map_le_sum v (fun k _ => pow_sub_one_ge v ha h k))
  have hS : v (∑ k ∈ Finset.range n, y ^ k) = 0 := by
    rw [e2, AddValuation.map_add_eq_of_lt_left v hlt, natCast_coprime v l hvl n hn]
  rw [e1, AddValuation.map_mul, h, hS, add_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
