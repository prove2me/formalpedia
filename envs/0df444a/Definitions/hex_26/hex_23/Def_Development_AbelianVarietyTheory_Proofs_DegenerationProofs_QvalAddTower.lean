-- Prove2me | Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QvalAddTower
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QvalAddTower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:09.276913+00:00
-- url     : https://prove2.me/theorems/26233550-aa56-5f4d-985e-94ab2cf114a9
-- title:
--   Qval Add Tower
-- statement:
--   Definitions and structural lemmas for Qval Add Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/QvalAddTower.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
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
namespace GlobalTheory.NestQVal
attribute [local instance] GlobalTheory.TorusExt.gtGroup
end GlobalTheory.NestQVal


