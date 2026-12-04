-- Prove2me | Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriod
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:32:32.096638+00:00
-- url     : https://prove2.me/theorems/9774f310-77db-593d-b8de-b89a85be1559
-- title:
--   Coeff Field Alg Closed In Function Field Of Aut Fix Period
-- statement:
--   Definitions and structural lemmas for Coeff Field Alg Closed In Function Field Of Aut Fix Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriod.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefficientFieldAlgClosedInFunctionFieldsOfPerio
import Definitions.hex_ab.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RegularFunctionConstOfFiniteValuesAnyLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompRat.FixedConstLevel
open Polynomial GlobalTheory.CompRat.FixedConst
end GlobalTheory.CompRat.FixedConstLevel


