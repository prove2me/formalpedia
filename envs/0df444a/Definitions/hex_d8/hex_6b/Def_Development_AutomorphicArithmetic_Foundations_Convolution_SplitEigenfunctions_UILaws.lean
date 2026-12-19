-- Prove2me | Definitions.hex_d8.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UILaws
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UILaws
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:03:04.478159+00:00
-- url     : https://prove2.me/theorems/d86b52eb-2da3-5833-bff4-5c27d23d25a8
-- title:
--   UILaws
-- statement:
--   Definitions and structural lemmas for UILaws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/UILaws.lean

import Definitions.hex_84.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SplitEig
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.V.Z.Bc
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.RankTwoDescent


