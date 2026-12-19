-- Prove2me | Definitions.hex_16.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_RightInv
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_RightInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:36:52.49425+00:00
-- url     : https://prove2.me/theorems/165f9db5-a15e-514f-b4e9-de5ea0a48cb4
-- title:
--   Right Inv
-- statement:
--   Definitions and structural lemmas for Right Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/RightInv.lean

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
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
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical


