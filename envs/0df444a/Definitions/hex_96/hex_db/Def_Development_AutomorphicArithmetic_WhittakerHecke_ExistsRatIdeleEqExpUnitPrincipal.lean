-- Prove2me | Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatIdeleEqExpUnitPrincipal
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatIdeleEqExpUnitPrincipal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:58:41.760941+00:00
-- url     : https://prove2.me/theorems/96db5cb5-946b-5bf4-879d-262828281d83
-- title:
--   Exists Rat Idele Eq Exp Unit Principal
-- statement:
--   Definitions and structural lemmas for Exists Rat Idele Eq Exp Unit Principal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsRatIdeleEqExpUnitPrincipal.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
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


