-- Prove2me | Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorNearFibresOfFiniteFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorNearFibresOfFiniteFlat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:02:21.555313+00:00
-- url     : https://prove2.me/theorems/ab27ce5d-780e-50d3-83c6-d2646ae8deee
-- title:
--   Exists Generator Near Fibres Of Finite Flat
-- statement:
--   Definitions and structural lemmas for Exists Generator Near Fibres Of Finite Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorNearFibresOfFiniteFlat.lean

import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_c7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOnSmallerOpenOfNonvanishingSectioStatement
import Definitions.hex_f7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsNonzeroOfIsClosedMapStatement
import Definitions.hex_d1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecializationClosedInAffineNeighbourhoodStatement
import Definitions.hex_66.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocalBaseChangeOfProperPropertiesStatement
import Definitions.hex_f6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonvanishingOverClosedPointFibreStatement
import Definitions.hex_46.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfFiniteFreeBaseChangeStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


