-- Prove2me | Definitions.hex_1a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBallStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBallStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:04:32.737925+00:00
-- url     : https://prove2.me/theorems/1aff3c50-da92-5ff9-ab66-045fffbb7099
-- title:
--   Discrete Series Coefficient Expansion Bound Ball Statement
-- statement:
--   Definitions and structural lemmas for Discrete Series Coefficient Expansion Bound Ball Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DiscreteSeriesCoefficientExpansionBoundBallStatement.lean

import Mathlib
import Definitions.hex_74.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBall
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


