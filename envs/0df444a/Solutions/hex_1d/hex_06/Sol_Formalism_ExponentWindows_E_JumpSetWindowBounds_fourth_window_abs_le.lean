-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.fourth_window_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:03.818051+00:00
-- url     : https://prove2.me/submissions/286b15be-8760-423d-a0ca-55867d0824ad

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {k : Kind} {g G₀ Sz η b hh : ℕ} {i : ℤ} (hG : G₀ ≤ g) (hη : η ≤ g) (hg : g ≤ hh)
    (hb : k ≠ Kind.thin → b + Sz ≤ hh) (hi : i ∈ win4 k g G₀ Sz η b) :
    |i| ≤ ((2 * hh : ℕ) : ℤ) := by
  rw [abs_le]
  cases k
  · simp only [win4, Finset.mem_Icc] at hi
    omega
  · have := hb (by decide)
    simp only [win4, Finset.mem_union, Finset.mem_Icc] at hi
    omega
  · have := hb (by decide)
    simp only [win4, Finset.mem_union, Finset.mem_Icc] at hi
    omega
end Formalism.ExponentWindows.E.JumpSetWindowBounds
