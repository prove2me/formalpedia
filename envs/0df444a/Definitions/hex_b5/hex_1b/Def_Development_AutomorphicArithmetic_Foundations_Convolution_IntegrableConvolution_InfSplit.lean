-- Prove2me | Definitions.hex_b5.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_InfSplit
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_InfSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:40:57.639621+00:00
-- url     : https://prove2.me/theorems/b51b0219-62c6-505d-b2f6-f75ff15de6be
-- title:
--   Inf Split
-- statement:
--   Definitions and structural lemmas for Inf Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/InfSplit.lean

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_b5.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GalSplit
import Definitions.hex_b2.hex_f8.Def_GroundTheory_GlobalFields_SemilocalAlgebras_InfiniteAdeleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Global.InfinitePlace
open scoped TensorProduct


