-- Prove2me | solution 1 for PiPower.pi_change_density
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:56.001722+00:00
-- url     : https://prove2.me/submissions/b19adb1e-a7a1-4660-b14a-aeeb4551f2a7

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
import Theorems.hex_9d.hex_5c.Thm_PiNormality_SmoothDenominators_scaled_lower_bound
import Theorems.hex_67.hex_78.Thm_PiPower_change_density
/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
namespace Nat



variable {n p : ℕ}



end Nat

open Filter

namespace PiPower



















private theorem scaled_bound (b : ℕ) (hb : 2 ≤ b) : ScaledBound Real.pi b := by
  intro v hv
  simpa [Nat.cast_sub (show 1 ≤ b by omega)] using
    PiNormality.SmoothDenominators.scaled_lower_bound
      PiNormality.RestrictedComparison.pi_power_denominator_lower_bound
      hb (c := b - 1) (by omega) hv









end PiPower
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => (changeCount Real.pi b n : ℝ) / Real.log n) atTop atTop :=
  change_density hb (scaled_bound b hb)
