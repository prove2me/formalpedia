-- Prove2me | solution 2 for GlobalTheory.FormalInv.mem_coeffsIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:50.333324+00:00
-- url     : https://prove2.me/submissions/bf73d045-931d-4360-a7fd-46a19f73638f

import Mathlib
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries Finsupp
noncomputable section
open GlobalTheory GlobalTheory.FormalInv
variable {σ τ υ ι : Type*} {R : Type*} [CommRing R]
theorem solution {κ : Type*} {S : Subring R} {w : κ → σ → ℕ} {g : κ → ℕ}
    {f : MvPowerSeries σ R} :
    f ∈ coeffsIn S w g ↔ ∀ d, (∀ k, weight (w k) d < g k) → coeff d f ∈ S := by 
  exact Iff.rfl
