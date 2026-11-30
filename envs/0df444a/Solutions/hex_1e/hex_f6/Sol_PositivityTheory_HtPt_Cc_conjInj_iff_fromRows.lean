-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.conjInj_iff_fromRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:40:51.933269+00:00
-- url     : https://prove2.me/submissions/fd6166eb-b5c2-4100-931e-b3f4ef183c42

import Definitions.hex_56.hex_9e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MapFirstPower
import Definitions.hex_ae.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcInjAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
namespace PositivityTheory.HtPt.Cc
theorem _root_.solution {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
    (p : ℕ) : ConjInj B p ↔ Function.Injective (Matrix.fromRows (hw B p) (am B p).transpose).mulVec := by
  have e : (Matrix.fromRows (hw B p) (am B p).transpose).mulVec =
      (Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) R).symm ∘ alpha B p := by
    funext u
    rw [Matrix.fromRows_mulVec, Function.comp_apply, alpha_apply]
    rfl
  rw [e, Equiv.comp_injective, ConjInj]
end PositivityTheory.HtPt.Cc
