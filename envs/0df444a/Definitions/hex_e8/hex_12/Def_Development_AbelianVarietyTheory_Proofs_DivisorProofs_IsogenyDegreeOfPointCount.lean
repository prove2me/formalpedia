-- Prove2me | Definitions.hex_e8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeOfPointCount
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeOfPointCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:57:42.051615+00:00
-- url     : https://prove2.me/theorems/e8125d5d-91fd-59b4-9867-cb4b8597fe24
-- title:
--   Isogeny Degree Of Point Count
-- statement:
--   Definitions and structural lemmas for Isogeny Degree Of Point Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyDegreeOfPointCount.lean

import Mathlib
import Definitions.hex_eb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


