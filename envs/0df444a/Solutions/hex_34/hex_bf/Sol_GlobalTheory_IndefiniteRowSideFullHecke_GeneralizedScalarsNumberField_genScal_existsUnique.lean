-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField.genScal_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:33:38.722353+00:00
-- url     : https://prove2.me/submissions/dacca524-1c4d-42d3-9948-fe7e95de36dc

import Mathlib
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] (y y' : FrPt Xo c S) (h : y'.x = y.x) :
    ∃! a : S, GenScal a y y' := by
  obtain ⟨a, ha, hu⟩ := y.gen (h ▸ y'.s)
  exact ⟨a, ⟨h, ha⟩, fun b ⟨_, hb⟩ => hu b hb⟩
end GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
