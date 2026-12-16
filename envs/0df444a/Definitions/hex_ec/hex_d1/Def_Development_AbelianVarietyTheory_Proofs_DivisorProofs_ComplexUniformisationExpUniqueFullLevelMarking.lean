-- Prove2me | Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationExpUniqueFullLevelMarking
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationExpUniqueFullLevelMarking
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:39:06.192396+00:00
-- url     : https://prove2.me/theorems/ecd116f1-d26c-57b9-9ea3-5870502c5bf5
-- title:
--   Complex Uniformisation Exp Unique Full Level Marking
-- statement:
--   Definitions and structural lemmas for Complex Uniformisation Exp Unique Full Level Marking, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationExpUniqueFullLevelMarking.lean

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationsSamePointDifferByIsometryStatement
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
namespace GlobalTheory.PELU
end GlobalTheory.PELU


