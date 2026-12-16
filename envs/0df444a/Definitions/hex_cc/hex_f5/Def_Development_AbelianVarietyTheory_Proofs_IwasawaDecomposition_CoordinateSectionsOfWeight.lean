-- Prove2me | Definitions.hex_cc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordinateSectionsOfWeight
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordinateSectionsOfWeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:27:31.979822+00:00
-- url     : https://prove2.me/theorems/ccf5e8bf-798f-5001-b27d-5b48d546cc44
-- title:
--   Coordinate Sections Of Weight
-- statement:
--   Definitions and structural lemmas for Coordinate Sections Of Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoordinateSectionsOfWeight.lean

import Mathlib
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseChange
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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
  GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.ShFam.ValCoord
open GlobalTheory.ShFam.Descent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
variable {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
end GlobalTheory.ShFam.ValCoord


