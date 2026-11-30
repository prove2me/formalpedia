-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.coeff_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:32.710366+00:00
-- url     : https://prove2.me/submissions/933f117d-d265-474c-8663-8eff470801b3

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
namespace GlobalTheory.PDA.Gen
theorem _root_.solution {J : Ideal B} {p q : PowerSeries B} (hp : ∀ n, n ≠ 0 → coeff n p ∈ J)
    (hq : ∀ n, n ≠ 0 → coeff n q ∈ J) (n : ℕ) (hn : n ≠ 0) : coeff n (p * q) ∈ J := by
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun k hk ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hk
  by_cases h : k.1 = 0
  · exact J.mul_mem_left _ (hq _ (by omega))
  · exact J.mul_mem_right _ (hp _ h)
end GlobalTheory.PDA.Gen
