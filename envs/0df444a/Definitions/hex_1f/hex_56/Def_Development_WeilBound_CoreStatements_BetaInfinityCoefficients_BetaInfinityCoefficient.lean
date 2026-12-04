-- Prove2me | Definitions.hex_1f.hex_56.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_BetaInfinityCoefficient
-- name    : Development_WeilBound_CoreStatements_BetaInfinityCoefficients_BetaInfinityCoefficient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:14:22.505819+00:00
-- url     : https://prove2.me/theorems/1f568ff8-aab9-5a2c-b45c-9247364e244e
-- title:
--   Beta Infinity Coefficient
-- statement:
--   Definitions and structural lemmas for Beta Infinity Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BetaInfinityCoefficients/BetaInfinityCoefficient.lean

import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace
end MainStatements.BetaInf


