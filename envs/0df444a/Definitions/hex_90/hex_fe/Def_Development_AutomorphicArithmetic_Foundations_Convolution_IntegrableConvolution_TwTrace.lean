-- Prove2me | Definitions.hex_90.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwTrace
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwTrace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:45:40.153983+00:00
-- url     : https://prove2.me/theorems/90fe0f33-5d25-5d2c-aa60-fc4813c1b062
-- title:
--   Tw Trace
-- statement:
--   Definitions and structural lemmas for Tw Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwTrace.lean

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_DiagOnly
import Definitions.hex_de.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace


