-- Prove2me | Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:32.89827+00:00
-- url     : https://prove2.me/theorems/273956e4-6fda-57c9-bb7d-9fb159e0ad6a
-- title:
--   LZIdem Sum Approx YDDUPf
-- statement:
--   Definitions and structural lemmas for LZIdem Sum Approx YDDUPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
section Tools
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
end Tools
section Transfer
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
variable {A' : Type} [CommRing A'] [Algebra A' K] (φ : A' →+* A) (h : algebraMap A' K = (algebraMap A K).comp φ)
include h
end Transfer
end LateralTheory.E.LZIdemSumApproxYDDUPf


