-- Prove2me | Definitions.hex_eb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:01.62943+00:00
-- url     : https://prove2.me/theorems/eb8943b3-bff1-5865-b8e5-262efd5ead39
-- title:
--   Gram Right Mul Action Laws
-- statement:
--   Definitions and structural lemmas for Gram Right Mul Action Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramRightMulActionLaws.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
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


