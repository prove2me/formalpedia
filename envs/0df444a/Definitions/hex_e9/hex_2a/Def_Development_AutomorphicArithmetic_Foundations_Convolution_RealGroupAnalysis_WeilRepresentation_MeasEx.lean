-- Prove2me | Definitions.hex_e9.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_MeasEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_MeasEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:07:35.940044+00:00
-- url     : https://prove2.me/theorems/e92a1f40-a63e-5bb9-9d1b-d28458927e0d
-- title:
--   Meas Ex
-- statement:
--   Definitions and structural lemmas for Meas Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/WeilRepresentation/MeasEx.lean

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_ed.hex_71.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BorHomeo
import Definitions.hex_d2.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BorHaar
import Definitions.hex_16.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_CptMeas
import Definitions.hex_17.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_Unimod
import Definitions.hex_f7.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_Iwa
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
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


