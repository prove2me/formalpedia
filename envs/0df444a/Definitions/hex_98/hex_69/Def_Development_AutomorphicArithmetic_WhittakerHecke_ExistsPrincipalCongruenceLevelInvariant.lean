-- Prove2me | Definitions.hex_98.hex_69.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsPrincipalCongruenceLevelInvariant
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsPrincipalCongruenceLevelInvariant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:59:54.386019+00:00
-- url     : https://prove2.me/theorems/9869d6c2-753a-527e-9cbd-27c1565fc5bb
-- title:
--   Exists Principal Congruence Level Invariant
-- statement:
--   Definitions and structural lemmas for Exists Principal Congruence Level Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsPrincipalCongruenceLevelInvariant.lean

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


