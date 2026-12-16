-- Prove2me | Definitions.hex_69.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalBundleModificationDescendsToGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalBundleModificationDescendsToGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:35.235987+00:00
-- url     : https://prove2.me/theorems/6910278c-7323-5de1-9583-2612dd2c5726
-- title:
--   Cubical Bundle Modification Descends To Group
-- statement:
--   Definitions and structural lemmas for Cubical Bundle Modification Descends To Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalBundleModificationDescendsToGroup.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_eb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentBijectiveAppStatement
import Definitions.hex_a3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppBijectiveOfFlatBaseChangeGlobalFunctionsStatement
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomainStatement
import Definitions.hex_49.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOffClosedFibreDescendedStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorDescendedBundleNearClosedPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.CubeDesc
end GlobalTheory.Mum.CubeDesc


