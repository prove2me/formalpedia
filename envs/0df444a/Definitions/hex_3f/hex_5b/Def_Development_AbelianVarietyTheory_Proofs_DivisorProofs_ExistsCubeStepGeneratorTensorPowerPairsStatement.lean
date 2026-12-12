-- Prove2me | Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeStepGeneratorTensorPowerPairsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeStepGeneratorTensorPowerPairsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:32:24.857704+00:00
-- url     : https://prove2.me/theorems/3f5b8c70-aae4-534c-9fb2-27a78180937b
-- title:
--   Exists Cube Step Generator Tensor Power Pairs Statement
-- statement:
--   Definitions and structural lemmas for Exists Cube Step Generator Tensor Power Pairs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubeStepGeneratorTensorPowerPairsStatement.lean

import Mathlib
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeStepGeneratorTensorPowerPairs
import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


