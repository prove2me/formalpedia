-- Prove2me | Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvPolyPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvPolyPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:39:45.254685+00:00
-- url     : https://prove2.me/theorems/c79a15e1-7110-544b-b897-026c3b56e5d1
-- title:
--   Curv Poly Pullback
-- statement:
--   Definitions and structural lemmas for Curv Poly Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvPolyPullback.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial ComplexConjugate
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.GoodMetric
namespace GlobalTheory.CurvatureSesquilinearExpansion
end GlobalTheory.CurvatureSesquilinearExpansion


