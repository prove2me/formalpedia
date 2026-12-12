-- Prove2me | Definitions.hex_4a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGermsZeroFiniteFreeBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGermsZeroFiniteFreeBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:39:38.510581+00:00
-- url     : https://prove2.me/theorems/4a1e2c28-94f3-53f9-82b7-3b909bafc01e
-- title:
--   Coefficient Germs Zero Finite Free Base Change
-- statement:
--   Definitions and structural lemmas for Coefficient Germs Zero Finite Free Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientGermsZeroFiniteFreeBaseChange.lean

import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
import Definitions.hex_7a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxProductLinearIndependent
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.FreeCoord
open GlobalTheory.BoxIndep TensorProduct
end GlobalTheory.Mum.FreeCoord


