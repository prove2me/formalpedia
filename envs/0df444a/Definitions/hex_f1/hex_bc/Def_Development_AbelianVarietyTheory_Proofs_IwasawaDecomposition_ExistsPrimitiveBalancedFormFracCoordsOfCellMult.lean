-- Prove2me | Definitions.hex_f1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveBalancedFormFracCoordsOfCellMult
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveBalancedFormFracCoordsOfCellMult
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:57:27.650485+00:00
-- url     : https://prove2.me/theorems/f1bcc104-ee55-5a03-9b09-9c0d6b8478ec
-- title:
--   Exists Primitive Balanced Form Frac Coords Of Cell Mult
-- statement:
--   Definitions and structural lemmas for Exists Primitive Balanced Form Frac Coords Of Cell Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimitiveBalancedFormFracCoordsOfCellMult.lean

import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
namespace GlobalTheory.PolFan
namespace CentreChoice
variable {O : Type} [CommRing O] {bar : O → O} {X : Type} [AddCommGroup X] [Module O X]
end CentreChoice
end GlobalTheory.PolFan


