-- Prove2me | Definitions.hex_b8.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_LintegralUnipotentQuotientRightInvariant
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_LintegralUnipotentQuotientRightInvariant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:59:17.705823+00:00
-- url     : https://prove2.me/theorems/b8f517e1-e53a-54cd-9df6-02a190136f95
-- title:
--   Lintegral Unipotent Quotient Right Invariant
-- statement:
--   Definitions and structural lemmas for Lintegral Unipotent Quotient Right Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/LintegralUnipotentQuotientRightInvariant.lean

import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_77.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_WtEx
import Definitions.hex_19.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_WtA
import Definitions.hex_b4.hex_33.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_WtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory.ConvolutionTheory.R2


