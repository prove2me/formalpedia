-- Prove2me | Definitions.hex_40.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfMarkedPeriodsFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfMarkedPeriodsFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:10:33.659475+00:00
-- url     : https://prove2.me/theorems/40aa8576-8d9c-53e4-86de-bad64461dbc3
-- title:
--   Complex Uniformisation Of Marked Periods Family
-- statement:
--   Definitions and structural lemmas for Complex Uniformisation Of Marked Periods Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationOfMarkedPeriodsFamily.lean

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationsSamePointDifferByIsometryStatement
import Definitions.hex_9c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteMarkedLatticePeriodRepresentativesStatement
import Definitions.hex_af.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasePointAndExponentialHolomorphicInPeriodsStatement
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapLiftsLocallyToPeriodFamiliesStatement
import Definitions.hex_74.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtTransportIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PELU
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
end GlobalTheory.PELU


