-- Prove2me | Definitions.hex_2a.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationAlgebraicHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationAlgebraicHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:22.628709+00:00
-- url     : https://prove2.me/theorems/2ae210ec-7eb6-507f-854e-aa66a46f584d
-- title:
--   Conjugation Algebraic Holds
-- statement:
--   Definitions and structural lemmas for Conjugation Algebraic Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConjugationAlgebraicHolds.lean

import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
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


