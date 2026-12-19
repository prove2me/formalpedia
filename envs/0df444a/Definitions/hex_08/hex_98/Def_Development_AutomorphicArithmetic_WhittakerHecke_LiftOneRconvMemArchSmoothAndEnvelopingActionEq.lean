-- Prove2me | Definitions.hex_08.hex_98.Def_Development_AutomorphicArithmetic_WhittakerHecke_LiftOneRconvMemArchSmoothAndEnvelopingActionEq
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_LiftOneRconvMemArchSmoothAndEnvelopingActionEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:46:32.35769+00:00
-- url     : https://prove2.me/theorems/0898e842-9f87-5e6a-a8c9-e3e2d16b1dc7
-- title:
--   Lift One Rconv Mem Arch Smooth And Enveloping Action Eq
-- statement:
--   Definitions and structural lemmas for Lift One Rconv Mem Arch Smooth And Enveloping Action Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LiftOneRconvMemArchSmoothAndEnvelopingActionEq.lean

import Definitions.hex_8c.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RconvSlice
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C


