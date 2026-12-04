-- Prove2me | Definitions.hex_a3.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:18:01.038586+00:00
-- url     : https://prove2.me/theorems/a372cbe3-eb43-5b0a-a012-c996b8ca1a94
-- title:
--   Rhs Int
-- statement:
--   Definitions and structural lemmas for Rhs Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RhsInt.lean

import Definitions.hex_e3.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisConjInt
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
end Formalism.FourierDecayAlt.P.PBH


