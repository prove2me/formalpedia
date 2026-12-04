-- Prove2me | Definitions.hex_62.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelOfGeometricHalfStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelOfGeometricHalfStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:47:55.8854+00:00
-- url     : https://prove2.me/theorems/6283d6df-5f3d-5357-8ad7-092cce01e41a
-- title:
--   Exists Semi Abelian Model Of Geometric Half Statement
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian Model Of Geometric Half Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSemiAbelianModelOfGeometricHalfStatement.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelOfGeometricHalf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory


