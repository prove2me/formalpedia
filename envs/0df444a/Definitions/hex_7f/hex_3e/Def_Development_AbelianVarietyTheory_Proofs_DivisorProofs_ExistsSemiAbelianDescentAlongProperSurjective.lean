-- Prove2me | Definitions.hex_7f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianDescentAlongProperSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianDescentAlongProperSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:34:34.622083+00:00
-- url     : https://prove2.me/theorems/7f3e6e05-0dfc-57a9-a8dd-2d89ceebc01f
-- title:
--   Exists Semi Abelian Descent Along Proper Surjective
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian Descent Along Proper Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianDescentAlongProperSurjective.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_65.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeparatedOfIsPullbackUniversallyClosedSurjectiStatement
import Definitions.hex_02.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyConnectedOfIsPullbackSurjectiveLftStatement
import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionGeometricFibresOfDescendedGroupStatement
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupMultiplicationDescendsProperSurjectionStatement
import Definitions.hex_04.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupUnitDescendsProperSurjectionStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupInverseDescendsProperSurjectionStatement
import Definitions.hex_98.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedCommGroupOfPullbackProperSurjectionStatement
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
namespace GlobalTheory.DescGrp
end GlobalTheory.DescGrp


