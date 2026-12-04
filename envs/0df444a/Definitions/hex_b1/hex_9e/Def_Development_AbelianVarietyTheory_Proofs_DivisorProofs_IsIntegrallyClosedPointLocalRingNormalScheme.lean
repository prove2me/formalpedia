-- Prove2me | Definitions.hex_b1.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedPointLocalRingNormalScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedPointLocalRingNormalScheme
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:44:59.945879+00:00
-- url     : https://prove2.me/theorems/b19e3a4a-d0c7-5fad-8a0c-6a2d53167a66
-- title:
--   Is Integrally Closed Point Local Ring Normal Scheme
-- statement:
--   Definitions and structural lemmas for Is Integrally Closed Point Local Ring Normal Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegrallyClosedPointLocalRingNormalScheme.lean

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair
namespace GlobalTheory.FieldPair
end GlobalTheory.FieldPair


