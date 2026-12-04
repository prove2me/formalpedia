-- Prove2me | Definitions.hex_e6.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormExpMulISubOne
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormExpMulISubOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:49:24.853403+00:00
-- url     : https://prove2.me/theorems/e6f88931-4f16-5141-8bc8-3de266969690
-- title:
--   Norm Exp Mul ISub One
-- statement:
--   Definitions and structural lemmas for Norm Exp Mul ISub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormExpMulISubOne.lean

import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end Formalism.FourierDecayAlt.P.StandardPairingDecay


