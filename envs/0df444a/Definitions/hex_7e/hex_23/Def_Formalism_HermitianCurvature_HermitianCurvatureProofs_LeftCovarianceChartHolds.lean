-- Prove2me | Definitions.hex_7e.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftCovarianceChartHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftCovarianceChartHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:14:14.858492+00:00
-- url     : https://prove2.me/theorems/7e23dd72-2f8f-5f73-8ae7-da793d9c43fc
-- title:
--   Left Covariance Chart Holds
-- statement:
--   Definitions and structural lemmas for Left Covariance Chart Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftCovarianceChartHolds.lean

import Definitions.hex_2a.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationAlgebraicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix Polynomial
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


