-- Prove2me | solution 1 for GlobalTheory.EisCongGen.not_dvd_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:23.199463+00:00
-- url     : https://prove2.me/submissions/fb317cfb-55f8-4ffc-97ca-9dd37b60d47e

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntModLevelPrimePowEqAddMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois GlobalTheory.EisCong
open GlobalTheory GlobalTheory.EisCongGen
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EisCongGen
theorem _root_.solution {N : ℕ} (hpN : ¬ p ∣ N) (n : ℕ) {a α : ℤ} (h0 : 0 < α) (h1 : α < (p : ℤ) ^ (n + 1))
    (ha : a ≡ N * α [ZMOD (p : ℤ) ^ (n + 1)]) : ¬ ((p : ℤ) ^ (n + 1) ∣ a) := by
  have hp : p.Prime := Fact.out
  intro hd1
  have hd2 : (p : ℤ) ^ (n + 1) ∣ N * α := (Int.ModEq.dvd ha).elim fun t ht => by
    refine ⟨t + a / (p : ℤ) ^ (n + 1), ?_⟩
    have := Int.ediv_mul_cancel hd1
    linear_combination ht - this
  have hcop : IsCoprime ((p : ℤ) ^ (n + 1)) (N : ℤ) :=
    IsCoprime.pow_left ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2
      (fun h => hpN (Int.natCast_dvd_natCast.1 h)))
  have := hcop.dvd_of_dvd_mul_left hd2
  exact absurd (Int.le_of_dvd h0 this) (not_le.2 h1)
end GlobalTheory.EisCongGen
