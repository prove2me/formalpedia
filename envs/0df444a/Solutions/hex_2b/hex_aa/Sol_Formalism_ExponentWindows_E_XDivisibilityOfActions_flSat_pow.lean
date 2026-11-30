-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.flSat_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:48.623503+00:00
-- url     : https://prove2.me/submissions/3f11fc37-96a7-4b59-9c45-13db6f96f668

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (h : S.FlSat) {s : ℕ} (hs : s < ell) (K : ℕ) {x : S.Lv}
    (hx : B.lc ^ K • x ∈ S.Fl s) : x ∈ S.Fl s := by
  induction K with
  | zero => simpa using hx
  | succ K ih =>
    apply ih
    apply h s hs
    rwa [smul_smul, ← pow_succ']
end Formalism.ExponentWindows.E.XDivisibilityOfActions
