-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_emod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:57:23.207586+00:00
-- url     : https://prove2.me/submissions/4c2fc133-7b29-444e-bf70-3cd908531621

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (a : ℤ) (i : ℤ) :
    (a + M * i) % ((p * M : ℕ) : ℤ) = a % M + M * ((a / M + i) % p) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨t, ht⟩ : ∃ t, t = a / M + i := ⟨_, rfl⟩
  have h1 := Int.emod_add_mul_ediv a M
  have h2 := Int.emod_add_mul_ediv t p
  have e1 : a + M * i = (a % M + M * (t % p)) + ((p * M : ℕ) : ℤ) * (t / p) := by
    push_cast
    linear_combination (-1 : ℤ) * h1 - (M : ℤ) * h2 - (M : ℤ) * ht
  rw [← ht, e1, Int.add_mul_emod_self_left]
  have h3 := Int.emod_nonneg a hM'.ne'
  have h4 := Int.emod_lt_of_pos a hM'
  have h5 := Int.emod_nonneg t hp'.ne'
  have h6 := Int.emod_lt_of_pos t hp'
  apply Int.emod_eq_of_lt
  · nlinarith [mul_nonneg hM'.le h5]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show t % p ≤ p - 1 by omega) hM'.le]
end GlobalTheory.EisDist
