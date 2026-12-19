-- Prove2me | Definitions.hex_31.hex_89.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerLintegralAbsPowBoundedOnMaximalCompact
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_WhittakerLintegralAbsPowBoundedOnMaximalCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:06:59.601965+00:00
-- url     : https://prove2.me/theorems/31896845-bae1-5182-a25a-ef6ae7083939
-- title:
--   Whittaker Lintegral Abs Pow Bounded On Maximal Compact
-- statement:
--   Definitions and structural lemmas for Whittaker Lintegral Abs Pow Bounded On Maximal Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerLintegralAbsPowBoundedOnMaximalCompact.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_f0.hex_2a.Def_Development_AutomorphicArithmetic_WhittakerHecke_LintegralIdeleRatPolyDecayMulNormRpowLtTop
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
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
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)


