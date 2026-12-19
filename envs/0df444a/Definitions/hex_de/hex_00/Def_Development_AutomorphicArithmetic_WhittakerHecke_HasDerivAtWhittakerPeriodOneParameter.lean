-- Prove2me | Definitions.hex_de.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasDerivAtWhittakerPeriodOneParameter
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_HasDerivAtWhittakerPeriodOneParameter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:04:52.637055+00:00
-- url     : https://prove2.me/theorems/de008604-e71d-5747-97a9-613b51f48ff4
-- title:
--   Has Deriv At Whittaker Period One Parameter
-- statement:
--   Definitions and structural lemmas for Has Deriv At Whittaker Period One Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/HasDerivAtWhittakerPeriodOneParameter.lean

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical


