-- Prove2me | solution 1 for GlobalTheory.ShFam.Horiz.frameCast_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:10:48.469835+00:00
-- url     : https://prove2.me/submissions/b15fa231-b9ed-4109-b3ba-345e34222b56

import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_25.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodUnfoldedFamilyPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz
namespace GlobalTheory.ShFam.Horiz
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
    {Z : Model Xo c β} {R : Type} [CommRing R] {φ : c.F →+* R} {x x' : Sp R ⟶ Z.X} (h : x = x')
    (g : EigFrame Z φ x) : (frameCast h g).v = g.v := by
  subst h; rfl
end GlobalTheory.ShFam.Horiz
