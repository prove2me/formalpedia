-- Prove2me | Definitions.hex_dd.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_DetAE
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_DetAE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:52:35.453813+00:00
-- url     : https://prove2.me/theorems/dd28de3b-ce8b-505c-bd37-b2e98d9e5090
-- title:
--   Det AE
-- statement:
--   Definitions and structural lemmas for Det AE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/DetAE.lean

import Definitions.hex_ed.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsTer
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
open UpperTheory.ConvolutionTheory.R2
open scoped Classical


