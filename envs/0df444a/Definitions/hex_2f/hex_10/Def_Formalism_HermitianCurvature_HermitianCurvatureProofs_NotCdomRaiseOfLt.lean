-- Prove2me | Definitions.hex_2f.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:40:29.531053+00:00
-- url     : https://prove2.me/theorems/2f108ed6-414c-4747-abc3-2b2656bad467
-- title:
--   Not Cdom Raise Of Lt
-- statement:
--   Definitions and structural lemmas for Not Cdom Raise Of Lt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NotCdomRaiseOfLt.lean

import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace QrCap
end QrCap
end Formalism.FourierDecayAlt.P


