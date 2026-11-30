-- Prove2me | Definitions.hex_0b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteMarkedDataInGenus
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteMarkedDataInGenus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:02:25.516116+00:00
-- url     : https://prove2.me/theorems/0b80fa7c-ec7a-491b-9346-676b305808f1
-- title:
--   Finite Marked Data In Genus
-- statement:
--   Definitions and structural lemmas for Finite Marked Data In Genus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FiniteMarkedDataInGenus.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteClassesOfTraceFormDualEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.MarkedGenus
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
end GlobalTheory.MarkedGenus


