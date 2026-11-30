-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.conjInj_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:50:45.695041+00:00
-- url     : https://prove2.me/submissions/fc389fb8-510f-43b2-bcfe-673d02b1599a

import Definitions.hex_56.hex_9e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MapFirstPower
import Definitions.hex_ae.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcInjAlg
import Theorems.hex_1b.hex_65.Thm_PositivityTheory_HtPt_Cc_mulVec_injective_map_iff
import Theorems.hex_1e.hex_f6.Thm_PositivityTheory_HtPt_Cc_conjInj_iff_fromRows
import Theorems.hex_cc.hex_0c.Thm_PositivityTheory_HtPt_Cc_map_mats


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
theorem _root_.solution {k k₂ : Type} [Field k] [Field k₂] {f : k →+* k₂} {d : ℕ} {O : Type} [CommRing O] [StarRing O]
    {B : FB k d O} {B₂ : FB k₂ d O} (h : IsMapOf f B B₂) (p : ℕ) : ConjInj B₂ p ↔ ConjInj B p := by
  obtain ⟨h1, h2⟩ := (map_mats k k₂ f d O B B₂ h).2.2 p
  rw [conjInj_iff_fromRows, conjInj_iff_fromRows, ← mulVec_injective_map_iff f, h1, h2, Matrix.fromRows_map,
    Matrix.transpose_map]
end PositivityTheory.HtPt.Cc
