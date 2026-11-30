-- Prove2me | solution 1 for GlobalTheory.CycInertial.val_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:58:19.29833+00:00
-- url     : https://prove2.me/submissions/9441fe57-f645-42f7-821b-9db38ef5b186

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution (w : Valuation K Γ) {z : K} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1)
    (r : Algebra.adjoin ℤ ({z} : Set K)) : w (r : K) ≤ 1 := by
  have hz1 : w z ≤ 1 := by
    by_contra h
    push_neg at h
    have h2 : w z ^ n = 1 := by rw [← map_pow, hz, map_one]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ] at h2
    have h3 := mul_le_mul' (one_le_pow₀ h.le : 1 ≤ w z ^ m) (le_refl (w z))
    rw [one_mul, h2] at h3
    exact absurd h (not_lt.mpr h3)
  obtain ⟨r, hr⟩ := r
  show w r ≤ 1
  induction hr using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hz1
  | algebraMap m =>
    rw [algebraMap_int_eq, eq_intCast]
    exact (Valuation.mem_integer_iff w _).mp (intCast_mem _ m)
  | add x y _ _ ihx ihy => exact (w.map_add x y).trans (max_le ihx ihy)
  | mul x y _ _ ihx ihy => rw [map_mul]; exact mul_le_one' ihx ihy
end GlobalTheory.CycInertial
