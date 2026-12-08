-- Prove2me | Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeIsometryConjSplitPointAnyLevel
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeIsometryConjSplitPointAnyLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T02:19:27.553832+00:00
-- url     : https://prove2.me/theorems/c3b1c08f-8af7-56f4-a916-04c6ce056b36
-- title:
--   Exists Lattice Isometry Conj Split Point Any Level
-- statement:
--   Definitions and structural lemmas for Exists Lattice Isometry Conj Split Point Any Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLatticeIsometryConjSplitPointAnyLevel.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjugationActsOnCmTorsionByMultiplicationStatement
import Definitions.hex_b7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CyclotomicCharacterEqCmMultiplierNormStatement
import Definitions.hex_cf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryOfConjugateSplitPoint
import Definitions.hex_0a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeLinearMapConjugateSplitPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompRat
end GlobalTheory.CompRat


