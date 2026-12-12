-- Prove2me | Definitions.hex_9c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivOfHasDivThetaSymmetricFunctionsDegreeFacto
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivOfHasDivThetaSymmetricFunctionsDegreeFacto
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:23.516696+00:00
-- url     : https://prove2.me/theorems/9cebf8f6-9a43-5f6a-9d11-9f78c01392f0
-- title:
--   Has Div Of Has Div Theta Symmetric Functions Degree Facto
-- statement:
--   Definitions and structural lemmas for Has Div Of Has Div Theta Symmetric Functions Degree Facto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDivOfHasDivThetaSymmetricFunctionsDegreeFacto.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDivMemOfEsymmPowDivMem
import Definitions.hex_95.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEsymmPowDivMemOfIsLocalRing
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
namespace GlobalTheory.UMin
end GlobalTheory.UMin


