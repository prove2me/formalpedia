-- Prove2me | Definitions.hex_fd.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilySRep
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilySRep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:04.819843+00:00
-- url     : https://prove2.me/theorems/fd7933a3-c831-5dd9-8d65-4bbfd2a9f285
-- title:
--   Exists Siegel Family SRep
-- statement:
--   Definitions and structural lemmas for Exists Siegel Family SRep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSiegelFamilySRep.lean

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCyclotomicBaseRingInvertingPrime
import Definitions.hex_13.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptySiegelFamilyOverArithmeticBaseStatement
import Definitions.hex_56.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilyLocalisedCyclotomicIntegersStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.ZM.SiegelLargeLevel
end GlobalTheory.ZM.SiegelLargeLevel


