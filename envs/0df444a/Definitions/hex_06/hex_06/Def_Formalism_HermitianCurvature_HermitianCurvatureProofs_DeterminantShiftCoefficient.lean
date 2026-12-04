-- Prove2me | Definitions.hex_06.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DeterminantShiftCoefficient
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_DeterminantShiftCoefficient
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:12:39.098755+00:00
-- url     : https://prove2.me/theorems/060630dd-a1f8-5137-822f-3656711dda88
-- title:
--   Determinant Shift Coefficient
-- statement:
--   Definitions and structural lemmas for Determinant Shift Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
def detShiftSub : Fin 2 → Polynomial ℂ := ![Polynomial.X, -1]
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


