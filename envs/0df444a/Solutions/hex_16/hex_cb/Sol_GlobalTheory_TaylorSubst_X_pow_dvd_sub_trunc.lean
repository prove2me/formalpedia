-- Prove2me | solution 1 for GlobalTheory.TaylorSubst.X_pow_dvd_sub_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:04.110749+00:00
-- url     : https://prove2.me/submissions/3ff0e980-f318-4e2f-8f22-6cddd62b7acd

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]
namespace GlobalTheory.TaylorSubst
theorem _root_.solution (χ : PowerSeries k) (n : ℕ) :
    (PowerSeries.X : PowerSeries k) ^ n ∣ χ - (PowerSeries.trunc n χ : PowerSeries k) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro i hi
  simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hi]
end GlobalTheory.TaylorSubst
