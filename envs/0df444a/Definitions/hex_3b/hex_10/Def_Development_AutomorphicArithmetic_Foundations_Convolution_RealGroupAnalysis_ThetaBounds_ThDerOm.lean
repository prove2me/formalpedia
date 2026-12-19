-- Prove2me | Definitions.hex_3b.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ThDerOm
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ThDerOm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T01:03:45.930284+00:00
-- url     : https://prove2.me/theorems/3b1079f9-531c-5d93-b301-dcd190195aa0
-- title:
--   Th Der Om
-- statement:
--   Definitions and structural lemmas for Th Der Om, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/ThDerOm.lean

import Definitions.hex_5a.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_UnfoldedThetaIntegralConvergesSimilitudeOne
import Definitions.hex_d4.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_IntegrableMulChar
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ThDer
import Definitions.hex_c0.hex_47.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ContinuousAb
import Definitions.hex_cb.hex_e8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ContinuousScalarFour
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical


