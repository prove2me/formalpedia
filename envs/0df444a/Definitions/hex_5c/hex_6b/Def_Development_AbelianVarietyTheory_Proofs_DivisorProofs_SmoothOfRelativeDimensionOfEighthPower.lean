-- Prove2me | Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfEighthPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfEighthPower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:47:15.908642+00:00
-- url     : https://prove2.me/theorems/5c6b947c-6c38-51a3-8a97-ef434ed2eb83
-- title:
--   Smooth Of Relative Dimension Of Eighth Power
-- statement:
--   Definitions and structural lemmas for Smooth Of Relative Dimension Of Eighth Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimensionOfEighthPower.lean

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDirectFactorOfIdempotentStatement
import Definitions.hex_03.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineBundleEighthPowerIsoPowStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmoothOfRelativeDimensionPowObj
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PowDim
end GlobalTheory.PowDim


