-- Prove2me | Definitions.hex_5a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenCoordinatesIdempotentRangeQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenCoordinatesIdempotentRangeQuotient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:53:48.330221+00:00
-- url     : https://prove2.me/theorems/5aa2c075-3256-502c-9736-2796df553f93
-- title:
--   Exists Eigen Coordinates Idempotent Range Quotient
-- statement:
--   Definitions and structural lemmas for Exists Eigen Coordinates Idempotent Range Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenCoordinatesIdempotentRangeQuotient.lean

import Mathlib
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIdempotentsOfComaximalStatement
import Definitions.hex_57.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientRetractPiQuotientOfSummandStatement
import Definitions.hex_9d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsRangeIdempotentOfRetractStatement
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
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
universe u
namespace GlobalTheory
end GlobalTheory


