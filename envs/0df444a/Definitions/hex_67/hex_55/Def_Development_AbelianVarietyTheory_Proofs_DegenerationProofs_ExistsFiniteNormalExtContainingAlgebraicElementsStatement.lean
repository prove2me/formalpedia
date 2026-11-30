-- Prove2me | Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalExtContainingAlgebraicElementsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalExtContainingAlgebraicElementsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:27.529334+00:00
-- url     : https://prove2.me/theorems/6755b6f2-b5f8-40fc-af70-3e7444e2b76f
-- title:
--   Exists Finite Normal Ext Containing Algebraic Elements Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Normal Ext Containing Algebraic Elements Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteNormalExtContainingAlgebraicElementsStatement.lean

import Mathlib
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalExtContainingAlgebraicElements
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis


