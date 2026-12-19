-- Prove2me | Definitions.hex_bf.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_OneOf
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_OneOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:25:30.330545+00:00
-- url     : https://prove2.me/theorems/bfd5a94d-96fa-595b-be5a-778d0ad3a143
-- title:
--   One Of
-- statement:
--   Definitions and structural lemmas for One Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/OneOf.lean

import Definitions.hex_62.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_NormInf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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


