-- Prove2me | Definitions.hex_4d.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_FourAe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_FourAe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:14.592335+00:00
-- url     : https://prove2.me/theorems/4dbeb076-6ac4-56f2-91e3-a4398a0c71a1
-- title:
--   Four Ae
-- statement:
--   Definitions and structural lemmas for Four Ae, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/FourAe.lean

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate


