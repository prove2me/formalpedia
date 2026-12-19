-- Prove2me | Definitions.hex_e4.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvPowers
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvPowers
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:38:47.42402+00:00
-- url     : https://prove2.me/theorems/e4d604e1-49ef-59c0-97bd-0b5426bbb260
-- title:
--   Cv Powers
-- statement:
--   Definitions and structural lemmas for Cv Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/CvPowers.lean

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
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
end
end UpperTheory.ConvolutionTheory.L1


