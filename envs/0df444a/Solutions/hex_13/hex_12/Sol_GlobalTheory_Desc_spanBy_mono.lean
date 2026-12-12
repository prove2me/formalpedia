-- Prove2me | solution 1 for GlobalTheory.Desc.spanBy_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:56.525604+00:00
-- url     : https://prove2.me/submissions/9b6eb0c6-ff52-486c-ac00-03c223044443

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_59.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanImageInterOfFlatLinearlyDisjointStatement
import Definitions.hex_6e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanImageOfForallHeightOneOverPrimeStatement
import Definitions.hex_ca.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomCoeffSpanSetSectionsFlatBaseChangeNormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc
namespace GlobalTheory.Desc
theorem _root_.solution {R₁ F₁ : Type} [CommRing R₁] [CommRing F₁] (c : R₁ →+* F₁) {T T' : Set F₁}
    (h : T ⊆ T') : spanBy c T ⊆ spanBy c T' := by
  rintro v ⟨n, r, t, ht, rfl⟩
  exact ⟨n, r, t, fun i => h (ht i), rfl⟩
end GlobalTheory.Desc
