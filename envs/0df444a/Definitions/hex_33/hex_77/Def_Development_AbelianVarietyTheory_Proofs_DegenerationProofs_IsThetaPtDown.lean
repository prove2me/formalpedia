-- Prove2me | Definitions.hex_33.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsThetaPtDown
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsThetaPtDown
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:01.180839+00:00
-- url     : https://prove2.me/theorems/33777532-e3ce-4f06-9a91-f5d67b2d1277
-- title:
--   Is Theta Pt Down
-- statement:
--   Definitions and structural lemmas for Is Theta Pt Down, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsThetaPtDown.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.ThetaNest
open ThetaCoord CommPairing GlobalLift
variable {S : Scheme.{0}} {T : Over S}
end GlobalTheory.ThetaNest


