-- Prove2me | solution 1 for GlobalTheory.Sieg.cthS_negI_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:22.896896+00:00
-- url     : https://prove2.me/submissions/7b91ce22-73ca-40f9-87b4-71ba0a351b40

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_50.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelModularSTransformStatement
import Definitions.hex_da.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductEqOddThetaProductQuotientStatement
import Definitions.hex_7c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLatticeStatement
import Definitions.hex_cc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductModularSTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory
open GlobalTheory.Sieg
namespace GlobalTheory
namespace Sieg
theorem _root_.solution (c : ℕ) (hc : Nat.Coprime c 6) : (-Complex.I) ^ (c ^ 2) = -Complex.I := by
  have h2 : Nat.Coprime c 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hc
  have hodd : Odd c := by
    rcases Nat.even_or_odd c with h | h
    · exfalso
      obtain ⟨j, hj⟩ := h
      have : 2 ∣ Nat.gcd c 2 := Nat.dvd_gcd ⟨j, by omega⟩ dvd_rfl
      rw [h2] at this
      omega
    · exact h
  obtain ⟨j, rfl⟩ := hodd
  have : (2 * j + 1) ^ 2 = 4 * (j ^ 2 + j) + 1 := by ring
  rw [this, pow_succ, pow_mul]
  have h4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    simp
  rw [h4, one_pow, one_mul]
end Sieg
end GlobalTheory
