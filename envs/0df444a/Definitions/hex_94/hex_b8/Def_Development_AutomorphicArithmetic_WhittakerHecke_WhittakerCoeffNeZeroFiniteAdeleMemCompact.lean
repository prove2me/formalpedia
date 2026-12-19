-- Prove2me | Definitions.hex_94.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffNeZeroFiniteAdeleMemCompact
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffNeZeroFiniteAdeleMemCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:08:55.162211+00:00
-- url     : https://prove2.me/theorems/94b806d9-4628-5c45-bd9c-71de0e5e7f5f
-- title:
--   Whittaker Coeff Ne Zero Finite Adele Mem Compact
-- statement:
--   Definitions and structural lemmas for Whittaker Coeff Ne Zero Finite Adele Mem Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerCoeffNeZeroFiniteAdeleMemCompact.lean

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_1f.hex_3f.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerUnipotentMulEqAdditiveCharMul
import Definitions.hex_89.hex_15.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsLevelUnipotentInvarianceAutomorphicForm
import Definitions.hex_8a.hex_cf.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsIsCompactAnnihilatorScaledIntegralAdeles
import Definitions.hex_44.hex_e2.Def_Development_AutomorphicArithmetic_WhittakerHecke_EmbedGL2DiagMulUnipotentThetaEq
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


