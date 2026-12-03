-- Prove2me | Definitions.hex_33.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUniqueStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:06.176075+00:00
-- url     : https://prove2.me/theorems/33f28066-1129-56a5-a160-4affc7e52b49
-- title:
--   Uniformisation Degeneration Data Unique Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Degeneration Data Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationDegenerationDataUniqueStatement.lean

import Mathlib
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


