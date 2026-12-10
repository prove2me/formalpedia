-- Prove2me | Definitions.hex_7a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFrameInvariantUnderDescentDatum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFrameInvariantUnderDescentDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:07:56.965726+00:00
-- url     : https://prove2.me/theorems/7aeb88d1-c5e5-5ddb-82ed-184ad7e87fec
-- title:
--   Twisted Frame Invariant Under Descent Datum
-- statement:
--   Definitions and structural lemmas for Twisted Frame Invariant Under Descent Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFrameInvariantUnderDescentDatum.lean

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
noncomputable section
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


