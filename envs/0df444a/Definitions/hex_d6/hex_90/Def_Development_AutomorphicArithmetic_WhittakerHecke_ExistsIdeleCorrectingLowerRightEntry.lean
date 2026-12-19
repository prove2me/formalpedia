-- Prove2me | Definitions.hex_d6.hex_90.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsIdeleCorrectingLowerRightEntry
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsIdeleCorrectingLowerRightEntry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:57:36.215792+00:00
-- url     : https://prove2.me/theorems/d6909f8a-496a-53a4-9b56-542fbff5c2ce
-- title:
--   Exists Idele Correcting Lower Right Entry
-- statement:
--   Definitions and structural lemmas for Exists Idele Correcting Lower Right Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsIdeleCorrectingLowerRightEntry.lean

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder


