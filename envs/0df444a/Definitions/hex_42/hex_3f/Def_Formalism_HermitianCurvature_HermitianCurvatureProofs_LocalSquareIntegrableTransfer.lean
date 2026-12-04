-- Prove2me | Definitions.hex_42.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalSquareIntegrableTransfer
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalSquareIntegrableTransfer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:29:31.872378+00:00
-- url     : https://prove2.me/theorems/423fa973-5fab-5be8-bd4a-04191309c887
-- title:
--   Local Square Integrable Transfer
-- statement:
--   Definitions and structural lemmas for Local Square Integrable Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalSquareIntegrableTransfer.lean

import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
import Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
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
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA
end


