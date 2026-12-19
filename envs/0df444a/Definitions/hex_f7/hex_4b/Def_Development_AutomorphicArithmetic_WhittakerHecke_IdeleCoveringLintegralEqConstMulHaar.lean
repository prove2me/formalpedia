-- Prove2me | Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCoveringLintegralEqConstMulHaar
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_IdeleCoveringLintegralEqConstMulHaar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:03:37.938877+00:00
-- url     : https://prove2.me/theorems/f74b9648-0773-5aca-8576-59002cfe1eea
-- title:
--   Idele Covering Lintegral Eq Const Mul Haar
-- statement:
--   Definitions and structural lemmas for Idele Covering Lintegral Eq Const Mul Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IdeleCoveringLintegralEqConstMulHaar.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_40.hex_af.Def_Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatIdeleEqExpUnitPrincipal
import Definitions.hex_07.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsCompactIntegralIdeleUnitsAndAbsEqOne
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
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


