-- Prove2me | Definitions.hex_b8.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_H1FiniteCoefficients
-- name    : Development_EtaleCohomology_EtaleSheaves_H1FiniteCoefficients
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:52.988468+00:00
-- url     : https://prove2.me/theorems/b8e561de-a6e9-51e9-a9a2-85444daa59c0
-- title:
--   H1 Finite Coefficients
-- statement:
--   Definitions and structural lemmas for H1 Finite Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1FiniteCoefficients.lean

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
namespace LateralTheory.E.NoetherianChartOverlapFiniteComplement
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
end LateralTheory.E.NoetherianChartOverlapFiniteComplement


