-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:10.948283+00:00
-- url     : https://prove2.me/submissions/446bab36-478c-45f5-9373-87cbbd25db28

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (L : Lat B n V) (i : ZMod n) (a : O) (v : V) : L.γ i (C a • v) = C a • L.γ i v := by
  rw [L.γ_semi]
  congr 1
  exact B.γ.commutes a
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
