-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.Efun_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:22:32.720102+00:00
-- url     : https://prove2.me/submissions/c1e51939-b481-445e-94d4-c37170e21dfb

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_a4.hex_bd.Thm_Formalism_ExponentWindows_E_S1_hom_phiIt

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
theorem _root_.solution {V' : Type} [AddCommGroup V'] [Module (PowerSeries O) V'] {L' : Lat B n V'}
    (h : LatHom L L') (i : ZMod n) :
    h.f (Efun Cu L j R i) = Efun Cu L' j (fun c => h.f (R c)) i :=
  hom_phiIt h _ _ _
end Formalism.ExponentWindows.E.S1
