-- Prove2me | Definitions.hex_bf.hex_70.Def_Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatRowLintegralAbsPowBounded
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatRowLintegralAbsPowBounded
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:05:05.588435+00:00
-- url     : https://prove2.me/theorems/bf70014c-d751-5b2b-a221-3ad21790101f
-- title:
--   Schwartz Bruhat Row Lintegral Abs Pow Bounded
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Row Lintegral Abs Pow Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SchwartzBruhatRowLintegralAbsPowBounded.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_f0.hex_2a.Def_Development_AutomorphicArithmetic_WhittakerHecke_LintegralIdeleRatPolyDecayMulNormRpowLtTop
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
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


