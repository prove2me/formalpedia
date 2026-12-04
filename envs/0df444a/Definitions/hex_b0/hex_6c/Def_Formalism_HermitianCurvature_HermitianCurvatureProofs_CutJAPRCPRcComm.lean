-- Prove2me | Definitions.hex_b0.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcComm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcComm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:31.959745+00:00
-- url     : https://prove2.me/theorems/b06c3202-4ed9-56c5-817b-eaffbe3e3381
-- title:
--   Cut JAPRCPRc Comm
-- statement:
--   Definitions and structural lemmas for Cut JAPRCPRc Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPRcComm.lean

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP


