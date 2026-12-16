-- Prove2me | Definitions.hex_28.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecOfAnypoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecOfAnypoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:44:55.684433+00:00
-- url     : https://prove2.me/theorems/28d04efb-663f-50de-bbd1-f5fe6f44505e
-- title:
--   Spec Of Anypoint
-- statement:
--   Definitions and structural lemmas for Spec Of Anypoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpecOfAnypoint.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_4f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesFlagsIffAdaptedFrameAtImage
import Definitions.hex_d8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperTriangularMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
namespace GlobalTheory.CarrySpec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
end GlobalTheory.CarrySpec
namespace GlobalTheory.CarrySpec
open MvPolynomial GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
end GlobalTheory.CarrySpec


