-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.Efun_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:54.190338+00:00
-- url     : https://prove2.me/submissions/edb8873b-a86b-4fcf-bf1e-a6eb87dfa1b1

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_90.hex_06.Thm_Formalism_ExponentWindows_E_S1_back_cut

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
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {c : ZMod n} (hc : c ∈ Cu.cuts) : Efun Cu L j R (c + j) = R c := by
  unfold Efun
  have e : c + (j : ZMod n) - j = c := by ring
  rw [e, back_cut Cu hc]
  simp [Lat.phiIt]
end Formalism.ExponentWindows.E.S1
