-- Prove2me | Definitions.hex_1c.hex_03.Def_Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactMeasureMapConjDiagEq
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactMeasureMapConjDiagEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:00:24.626754+00:00
-- url     : https://prove2.me/theorems/1c033302-e5bf-5e28-8998-cf87eda441a4
-- title:
--   Maximal Compact Measure Map Conj Diag Eq
-- statement:
--   Definitions and structural lemmas for Maximal Compact Measure Map Conj Diag Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MaximalCompactMeasureMapConjDiagEq.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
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


