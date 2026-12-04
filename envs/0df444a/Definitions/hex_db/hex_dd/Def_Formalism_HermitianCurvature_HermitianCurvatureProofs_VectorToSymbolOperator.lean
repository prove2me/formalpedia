-- Prove2me | Definitions.hex_db.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorToSymbolOperator
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorToSymbolOperator
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:10.316704+00:00
-- url     : https://prove2.me/theorems/dbdd77fa-ae07-5427-bf8e-d7ef6b4809ba
-- title:
--   Vector To Symbol Operator
-- statement:
--   Definitions and structural lemmas for Vector To Symbol Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VectorToSymbolOperator.lean

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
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
namespace IdentityZeroOperators
variable {d : ℕ}
def idOp (d : ℕ) : SOp d := ⟨0, fun _ _ _ => 1⟩
def zeroOp (d m : ℕ) : SOp d := ⟨m, fun _ _ _ => 0⟩
end IdentityZeroOperators
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


