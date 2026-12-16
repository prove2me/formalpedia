-- Prove2me | Definitions.hex_c0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieConditionSummandResidueCharP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieConditionSummandResidueCharP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:05.691459+00:00
-- url     : https://prove2.me/theorems/c0176a11-283b-53bc-a9f0-04dda141ec3c
-- title:
--   Exists Lie Condition Summand Residue Char P
-- statement:
--   Definitions and structural lemmas for Exists Lie Condition Summand Residue Char P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieConditionSummandResidueCharP.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenCoordinatesIdempotentRangeQuotientStatement
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSigmaStableSummandFromLiftedEigenCoordsStatement
import Definitions.hex_9b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoritaSpreadStableSummandLieDecompositionStatement
import Definitions.hex_e3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixActionOfPadicOrderSplittingStatement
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
open IsLocalRing


