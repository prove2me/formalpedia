-- Prove2me | Definitions.hex_67.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliGeometricPointEqOfSameFibreActionLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliGeometricPointEqOfSameFibreActionLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:45.681428+00:00
-- url     : https://prove2.me/theorems/67ca78d4-63fb-503a-8d37-1a4ff3ca7169
-- title:
--   Moduli Geometric Point Eq Of Same Fibre Action Level
-- statement:
--   Definitions and structural lemmas for Moduli Geometric Point Eq Of Same Fibre Action Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuliGeometricPointEqOfSameFibreActionLevel.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UMin
end GlobalTheory.UMin


