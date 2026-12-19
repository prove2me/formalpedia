-- Prove2me | Definitions.hex_c8.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_UnfoldSum
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_UnfoldSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:48:30.837372+00:00
-- url     : https://prove2.me/theorems/c8cf554c-4555-58d3-b567-505b588f3f6d
-- title:
--   Unfold Sum
-- statement:
--   Definitions and structural lemmas for Unfold Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/UnfoldSum.lean

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_9e.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_MeasMul
import Definitions.hex_02.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_UnfL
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical ENNReal nonZeroDivisors


