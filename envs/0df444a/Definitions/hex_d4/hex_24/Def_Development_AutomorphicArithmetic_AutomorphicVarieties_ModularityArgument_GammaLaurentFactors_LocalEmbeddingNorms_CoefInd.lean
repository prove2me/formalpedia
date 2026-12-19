-- Prove2me | Definitions.hex_d4.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_CoefInd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_CoefInd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T05:53:32.754875+00:00
-- url     : https://prove2.me/theorems/d424270b-eac2-5f94-a169-edce0208595b
-- title:
--   Coef Ind
-- statement:
--   Definitions and structural lemmas for Coef Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/CoefInd.lean

import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_HodgeTateFromSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.GodementJacquet
open Matrix GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic MeasureTheory GroundTheory.Automorphic.Measures
  GroundTheory.Automorphic.GJMatrix
open scoped NNReal ENNReal Pointwise
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


