-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.thick_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:14.829709+00:00
-- url     : https://prove2.me/submissions/22e6f6aa-c056-4663-8d33-90cbd4ee7ffb

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {n : ℕ} {Cu : Cuts n} {kd : ZMod n → Kind} {j : ℕ}
    (hthin : ∀ c ∈ Cu.cuts, ∀ k : ℕ, 1 ≤ k → k ≤ j → kd (c + (k : ZMod n)) = Kind.thin)
    {c : ZMod n} (hc : c ∈ Cu.cuts) {s : ℕ} (hs : s < Cu.ell c) (hk : kindAt kd c s ≠ Kind.thin) :
    s < Cu.ell c - j := by
  by_contra hlt
  apply hk
  have h1 := hthin _ (Cu.prev_mem c hc) (Cu.ell c - s) (by omega) (by omega)
  have h2 : c - (Cu.ell c : ZMod n) + ((Cu.ell c - s : ℕ) : ZMod n) = c - (s : ZMod n) := by
    rw [Nat.cast_sub hs.le]
    ring
  rw [h2] at h1
  exact h1
end Formalism.ExponentWindows.E.JumpSetWindowBounds
