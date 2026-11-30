-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIt_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:10:44.763724+00:00
-- url     : https://prove2.me/submissions/b81039b3-62ab-4d90-bf5e-afcc5ce292ea

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_77.hex_75.Thm_Formalism_ExponentWindows_E_S1_phiIter_lc
import Theorems.hex_0e.hex_72.Thm_Formalism_ExponentWindows_E_S1_phiIt_smul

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
theorem _root_.solution (i : ZMod n) (k s : ℕ) (v : V) :
    L.phiIt i k (B.lc ^ s • v) = B.lc ^ s • L.phiIt i k v := by
  rw [phiIt_smul, phiIter_lc]
end Formalism.ExponentWindows.E.S1
