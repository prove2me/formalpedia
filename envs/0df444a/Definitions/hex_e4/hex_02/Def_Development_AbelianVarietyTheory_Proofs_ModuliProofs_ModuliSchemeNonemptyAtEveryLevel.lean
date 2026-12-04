-- Prove2me | Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeNonemptyAtEveryLevel
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeNonemptyAtEveryLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:42:17.094638+00:00
-- url     : https://prove2.me/theorems/e4028be7-a056-514e-86c5-70180431899d
-- title:
--   Moduli Scheme Nonempty At Every Level
-- statement:
--   Definitions and structural lemmas for Moduli Scheme Nonempty At Every Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ModuliSchemeNonemptyAtEveryLevel.lean

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliPrimePowerFullLevelStatement
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyCmModuliOfDeeperLevelStatement
import Definitions.hex_0a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelWithOddPrimeFirstNumberStatement
import Definitions.hex_9d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyModuliOfLevelDvdStatement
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
namespace GlobalTheory.ZM
end GlobalTheory.ZM


