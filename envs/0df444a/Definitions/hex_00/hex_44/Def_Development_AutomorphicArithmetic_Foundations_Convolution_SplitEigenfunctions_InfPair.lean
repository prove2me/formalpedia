-- Prove2me | Definitions.hex_00.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfPair
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfPair
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:01:56.989701+00:00
-- url     : https://prove2.me/theorems/00444e54-9e47-5d06-8059-93f155fc9020
-- title:
--   Inf Pair
-- statement:
--   Definitions and structural lemmas for Inf Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfPair.lean

import Definitions.hex_84.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SplitEig
import Definitions.hex_50.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfCharConjEmbeddingNegOfInvariantPairing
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


