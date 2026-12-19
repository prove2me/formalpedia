-- Prove2me | Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_WhittakerHecke_FalseOfLandauNonnegEulerFactorsEntire
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_FalseOfLandauNonnegEulerFactorsEntire
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:53:10.081927+00:00
-- url     : https://prove2.me/theorems/33ec87be-dbbc-5a37-90f6-779c1821f127
-- title:
--   False Of Landau Nonneg Euler Factors Entire
-- statement:
--   Definitions and structural lemmas for False Of Landau Nonneg Euler Factors Entire, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FalseOfLandauNonnegEulerFactorsEntire.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ComplexOrder


