-- Prove2me | Definitions.hex_5b.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OlocEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OlocEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:59:39.542342+00:00
-- url     : https://prove2.me/theorems/5b411d85-feed-5f68-8c65-895c4b70af58
-- title:
--   Oloc Ex
-- statement:
--   Definitions and structural lemmas for Oloc Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/OlocEx.lean

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace


