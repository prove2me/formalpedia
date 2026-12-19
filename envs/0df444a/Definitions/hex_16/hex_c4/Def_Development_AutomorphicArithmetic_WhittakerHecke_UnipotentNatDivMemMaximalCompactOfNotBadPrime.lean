-- Prove2me | Definitions.hex_16.hex_c4.Def_Development_AutomorphicArithmetic_WhittakerHecke_UnipotentNatDivMemMaximalCompactOfNotBadPrime
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_UnipotentNatDivMemMaximalCompactOfNotBadPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:01:17.051401+00:00
-- url     : https://prove2.me/theorems/16c4052b-3b02-5e2f-bd05-c1b39a43e826
-- title:
--   Unipotent Nat Div Mem Maximal Compact Of Not Bad Prime
-- statement:
--   Definitions and structural lemmas for Unipotent Nat Div Mem Maximal Compact Of Not Bad Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/UnipotentNatDivMemMaximalCompactOfNotBadPrime.lean

import Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Xg
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder


