-- Prove2me | Definitions.hex_77.hex_94.Def_Development_AutomorphicArithmetic_TwistedTraces_IntegralOpEigenlineScalarOfTwist
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IntegralOpEigenlineScalarOfTwist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:14:49.475398+00:00
-- url     : https://prove2.me/theorems/779432a8-7151-514f-80c9-3d0088f9b06f
-- title:
--   Integral Op Eigenline Scalar Of Twist
-- statement:
--   Definitions and structural lemmas for Integral Op Eigenline Scalar Of Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IntegralOpEigenlineScalarOfTwist.lean

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_53.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_TraceLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace


