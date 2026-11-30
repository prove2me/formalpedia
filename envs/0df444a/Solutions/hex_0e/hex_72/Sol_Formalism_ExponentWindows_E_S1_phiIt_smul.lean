-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:32:57.338693+00:00
-- url     : https://prove2.me/submissions/39fde204-59da-44d7-a255-c95b8ffcadb3

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (i : ZMod n) (k : ℕ) (a : PowerSeries O) (v : V) :
    L.phiIt i k (a • v) = ((⇑B.φ)^[k] a) • L.phiIt i k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [phiIt_succ, ih, L.φ_semi, Function.iterate_succ_apply']; rfl
end Formalism.ExponentWindows.E.S1
