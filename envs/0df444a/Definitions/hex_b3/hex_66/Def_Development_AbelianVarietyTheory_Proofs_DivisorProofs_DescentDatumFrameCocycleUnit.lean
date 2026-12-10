-- Prove2me | Definitions.hex_b3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumFrameCocycleUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumFrameCocycleUnit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T05:01:49.781192+00:00
-- url     : https://prove2.me/theorems/b366502f-d7a4-53de-8368-80295b064c7d
-- title:
--   Descent Datum Frame Cocycle Unit
-- statement:
--   Definitions and structural lemmas for Descent Datum Frame Cocycle Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescentDatumFrameCocycleUnit.lean

import Mathlib
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
set_option autoImplicit false
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


