-- Prove2me | Definitions.hex_54.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchSlotEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchSlotEx
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:43:23.367492+00:00
-- url     : https://prove2.me/theorems/543b007e-ed81-5a0f-a7e2-18288dce93d3
-- title:
--   Arch Slot Ex
-- statement:
--   Definitions and structural lemmas for Arch Slot Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/ArchSlotEx.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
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
open scoped ComplexConjugate
namespace UpperTheory.ConvolutionTheory.L1
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
end
end UpperTheory.ConvolutionTheory.L1


