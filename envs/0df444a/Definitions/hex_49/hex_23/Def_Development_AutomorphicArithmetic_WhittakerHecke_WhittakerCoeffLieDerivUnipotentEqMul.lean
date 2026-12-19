-- Prove2me | Definitions.hex_49.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffLieDerivUnipotentEqMul
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffLieDerivUnipotentEqMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:09:01.08955+00:00
-- url     : https://prove2.me/theorems/4923859f-b5ca-59ea-8bbf-78c8950ac2b0
-- title:
--   Whittaker Coeff Lie Deriv Unipotent Eq Mul
-- statement:
--   Definitions and structural lemmas for Whittaker Coeff Lie Deriv Unipotent Eq Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerCoeffLieDerivUnipotentEqMul.lean

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_1f.hex_3f.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerUnipotentMulEqAdditiveCharMul
import Definitions.hex_de.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasDerivAtWhittakerPeriodOneParameter
import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_WhittakerHecke_ArchimedeanConjugateCurveOneParameterSubgroup
import Definitions.hex_13.hex_3a.Def_Development_AutomorphicArithmetic_WhittakerHecke_DiagonalMulArchimedeanCurveEqUnipotentMul
import Definitions.hex_42.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_StandardAddCharNegArchimedeanRat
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


