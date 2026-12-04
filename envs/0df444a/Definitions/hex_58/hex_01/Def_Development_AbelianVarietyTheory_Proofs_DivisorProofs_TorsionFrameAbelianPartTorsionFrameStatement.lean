-- Prove2me | Definitions.hex_58.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFrameAbelianPartTorsionFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFrameAbelianPartTorsionFrameStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:34.389186+00:00
-- url     : https://prove2.me/theorems/5801bce7-cd0d-5bef-a79a-35bf4870e8d6
-- title:
--   Torsion Frame Abelian Part Torsion Frame Statement
-- statement:
--   Definitions and structural lemmas for Torsion Frame Abelian Part Torsion Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFrameAbelianPartTorsionFrameStatement.lean

import Mathlib
import Definitions.hex_75.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFrameAbelianPartTorsionFrame
import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
open GlobalTheory.Poinc.Tors


