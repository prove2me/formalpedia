-- Prove2me | Definitions.hex_7e.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PushTens
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PushTens
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:38:44.614481+00:00
-- url     : https://prove2.me/theorems/7e3c7d22-1b48-5cee-888e-c98f0da9c491
-- title:
--   Push Tens
-- statement:
--   Definitions and structural lemmas for Push Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/PushTens.lean

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_78.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace UpperTheory.ConvolutionTheory.L1
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end
end UpperTheory.ConvolutionTheory.L1


