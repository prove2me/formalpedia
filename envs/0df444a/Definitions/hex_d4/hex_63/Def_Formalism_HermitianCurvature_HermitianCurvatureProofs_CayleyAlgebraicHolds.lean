-- Prove2me | Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:42:11.386437+00:00
-- url     : https://prove2.me/theorems/d463ddd5-8c63-58c6-8b74-e8224e7e38c1
-- title:
--   Cayley Algebraic Holds
-- statement:
--   Definitions and structural lemmas for Cayley Algebraic Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace UnitInverseArithmetic
variable {n : Type*} [Fintype n] [DecidableEq n]
end UnitInverseArithmetic
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


