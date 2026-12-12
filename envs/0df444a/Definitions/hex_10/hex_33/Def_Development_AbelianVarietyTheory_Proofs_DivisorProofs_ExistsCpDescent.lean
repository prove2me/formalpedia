-- Prove2me | Definitions.hex_10.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCpDescent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCpDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:06:02.216932+00:00
-- url     : https://prove2.me/theorems/10335888-34ff-555c-a8a7-d55b80ff8ee3
-- title:
--   Exists Cp Descent
-- statement:
--   Definitions and structural lemmas for Exists Cp Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCpDescent.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_3a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralOfTorsion
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomainStatement
import Definitions.hex_a3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppBijectiveOfFlatBaseChangeGlobalFunctionsStatement
import Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPowersCartesianGroupSquareStatement
import Definitions.hex_73.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportedGeneratorDescendBijectiveAppStatement
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalStructureOfPushedPointValuesCubeFunctionStatement
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeSymmCompatDescendsFromPushedPointsStatement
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
namespace GlobalTheory.Mum.CPDesc
end GlobalTheory.Mum.CPDesc
namespace GlobalTheory.Mum
open CPDesc
end GlobalTheory.Mum


