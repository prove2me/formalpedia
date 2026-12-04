-- Prove2me | Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T19:14:36.793223+00:00
-- url     : https://prove2.me/theorems/3a6c11dc-fc04-564c-b47a-e59b804ce21d
-- title:
--   Transfer Square Integrable Holds
-- statement:
--   Definitions and structural lemmas for Transfer Square Integrable Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSquareIntegrableHolds.lean

import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
namespace Formalism.FourierDecayAlt.P.CutMP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP


