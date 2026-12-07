-- Prove2me | Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:38.009344+00:00
-- url     : https://prove2.me/theorems/517ad849-13de-54d7-90fd-3defe14e6c21
-- title:
--   PWIdeal Primes
-- statement:
--   Definitions and structural lemmas for PWIdeal Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrimes.lean

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global.Quadratic
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end GroundTheory.Heights₂.Heights.ChowlaSelberg


