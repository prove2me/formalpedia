-- Prove2me | Definitions.hex_d0.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_Fourier
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_Fourier
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:30:11.935206+00:00
-- url     : https://prove2.me/theorems/d0c31f55-6fbc-5afd-bdaa-291185d6412f
-- title:
--   Fourier
-- statement:
--   Definitions and structural lemmas for Fourier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/Fourier.lean

import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.LinearIndependent.Basic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Ws.H5


