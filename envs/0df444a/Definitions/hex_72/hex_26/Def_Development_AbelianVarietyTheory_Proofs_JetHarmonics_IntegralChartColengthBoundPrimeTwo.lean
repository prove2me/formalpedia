-- Prove2me | Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartColengthBoundPrimeTwo
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartColengthBoundPrimeTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T22:54:47.460062+00:00
-- url     : https://prove2.me/theorems/7226597f-7766-5af0-a109-aacd1915cd54
-- title:
--   Integral Chart Colength Bound Prime Two
-- statement:
--   Definitions and structural lemmas for Integral Chart Colength Bound Prime Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartColengthBoundPrimeTwo.lean

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegersStatement
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRingStatement
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyUniformisedFormalChartAlgebraicPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CharDepth
end GlobalTheory.CharDepth


