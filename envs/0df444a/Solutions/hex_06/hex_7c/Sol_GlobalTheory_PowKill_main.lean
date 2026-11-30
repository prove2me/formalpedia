-- Prove2me | solution 1 for GlobalTheory.PowKill.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:00:05.082005+00:00
-- url     : https://prove2.me/submissions/2cec2ce4-b9ae-48ef-9582-b4d5c6ac88db

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_09.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeri
import Theorems.hex_01.hex_71.Thm_GlobalTheory_PowKill_exists_pow_smul_eq_zero
import Theorems.hex_62.hex_e8.Thm_GlobalTheory_PowKill_l_mem_maximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.PowKill
namespace GlobalTheory.PowKill
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] (Mo : Type) [AddCommGroup Mo]
    [Module (A O K) Mo], IsFiniteLength (A O K) Mo → ∃ m : ℕ, ∀ q : Mo, ((l : A O K) ^ m) • q = 0 :=
  fun O K _ _ _ _ _ l _ _ _ _ _ h => exists_pow_smul_eq_zero (l_mem_maximal (K := K) l) h
end GlobalTheory.PowKill
