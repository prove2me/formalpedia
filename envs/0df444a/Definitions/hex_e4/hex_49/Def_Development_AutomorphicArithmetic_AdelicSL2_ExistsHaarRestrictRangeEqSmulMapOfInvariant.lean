-- Prove2me | Definitions.hex_e4.hex_49.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsHaarRestrictRangeEqSmulMapOfInvariant
-- name    : Development_AutomorphicArithmetic_AdelicSL2_ExistsHaarRestrictRangeEqSmulMapOfInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:05:27.925884+00:00
-- url     : https://prove2.me/theorems/e449952f-322c-56c5-a27e-241a3731d5db
-- title:
--   Exists Haar Restrict Range Eq Smul Map Of Invariant
-- statement:
--   Definitions and structural lemmas for Exists Haar Restrict Range Eq Smul Map Of Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/ExistsHaarRestrictRangeEqSmulMapOfInvariant.lean

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb
open scoped Classical ENNReal NNReal


