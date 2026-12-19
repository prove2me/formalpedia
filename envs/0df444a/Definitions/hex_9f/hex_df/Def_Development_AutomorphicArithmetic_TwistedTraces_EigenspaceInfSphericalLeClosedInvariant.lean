-- Prove2me | Definitions.hex_9f.hex_df.Def_Development_AutomorphicArithmetic_TwistedTraces_EigenspaceInfSphericalLeClosedInvariant
-- name    : Development_AutomorphicArithmetic_TwistedTraces_EigenspaceInfSphericalLeClosedInvariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:02:36.596262+00:00
-- url     : https://prove2.me/theorems/9fdf64a9-0229-5883-84e7-fcc98848af09
-- title:
--   Eigenspace Inf Spherical Le Closed Invariant
-- statement:
--   Definitions and structural lemmas for Eigenspace Inf Spherical Le Closed Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigenspaceInfSphericalLeClosedInvariant.lean

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CompatEx
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C


