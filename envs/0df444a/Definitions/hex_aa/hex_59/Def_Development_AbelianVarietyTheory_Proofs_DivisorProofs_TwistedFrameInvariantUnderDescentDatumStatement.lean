-- Prove2me | Definitions.hex_aa.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFrameInvariantUnderDescentDatumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFrameInvariantUnderDescentDatumStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:48:04.824998+00:00
-- url     : https://prove2.me/theorems/aa591ed6-6c2b-5488-830d-f749dcaf507d
-- title:
--   Twisted Frame Invariant Under Descent Datum Statement
-- statement:
--   Definitions and structural lemmas for Twisted Frame Invariant Under Descent Datum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFrameInvariantUnderDescentDatumStatement.lean

import Mathlib
import Definitions.hex_7a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFrameInvariantUnderDescentDatum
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


