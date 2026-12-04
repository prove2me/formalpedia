-- Prove2me | Definitions.hex_d0.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorLinearHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorLinearHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:03:57.735907+00:00
-- url     : https://prove2.me/theorems/d02f9bcb-1241-5214-b9cb-b5508cb1b4cb
-- title:
--   Symbol Operator Linear Holds
-- statement:
--   Definitions and structural lemmas for Symbol Operator Linear Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorLinearHolds.lean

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
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


