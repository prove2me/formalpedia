-- Prove2me | Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftSummandLieResidueCharZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftSummandLieResidueCharZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:43:39.384633+00:00
-- url     : https://prove2.me/theorems/28aac0d5-1b46-5f66-9629-957d5fd6fb19
-- title:
--   Exists Lift Summand Lie Residue Char Zero
-- statement:
--   Definitions and structural lemmas for Exists Lift Summand Lie Residue Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftSummandLieResidueCharZero.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_56.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerateStatement
import Definitions.hex_b8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOfIntegersTraceMulLeftNondegenerateStatement
import Definitions.hex_2e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerateStatement
import Definitions.hex_30.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalEigenIdempotentsOfSeparabilityStatement
import Definitions.hex_f4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSeparabilityAverageStatement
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
set_option autoImplicit false
namespace GlobalTheory.HTSummand
end GlobalTheory.HTSummand


