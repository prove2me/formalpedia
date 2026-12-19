-- Prove2me | Definitions.hex_43.hex_b2.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayOfRankZero
-- name    : Development_AutomorphicArithmetic_TwistedTraces_CuspDecayOfRankZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:37:55.95668+00:00
-- url     : https://prove2.me/theorems/43b2e0cb-e82f-5f77-ab30-0fbacde23548
-- title:
--   Cusp Decay Of Rank Zero
-- statement:
--   Definitions and structural lemmas for Cusp Decay Of Rank Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CuspDecayOfRankZero.lean

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ContDiff


