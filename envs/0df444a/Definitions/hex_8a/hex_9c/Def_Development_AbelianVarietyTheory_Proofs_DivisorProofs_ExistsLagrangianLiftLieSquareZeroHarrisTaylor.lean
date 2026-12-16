-- Prove2me | Definitions.hex_8a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLagrangianLiftLieSquareZeroHarrisTaylor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLagrangianLiftLieSquareZeroHarrisTaylor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:21.587113+00:00
-- url     : https://prove2.me/theorems/8a9c4123-bdc8-526a-adb7-f255d4c65479
-- title:
--   Exists Lagrangian Lift Lie Square Zero Harris Taylor
-- statement:
--   Definitions and structural lemmas for Exists Lagrangian Lift Lie Square Zero Harris Taylor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLagrangianLiftLieSquareZeroHarrisTaylor.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentImaginaryQuadraticEigenCrystalStatement
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieConditionSummandResidueCharPStatement
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftSummandLieResidueCharZeroStatement
import Definitions.hex_3f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCompletionSupIdealSmulEqStatement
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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
namespace GlobalTheory.HTSummand
end GlobalTheory.HTSummand


