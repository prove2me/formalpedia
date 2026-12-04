-- Prove2me | Definitions.hex_5f.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSquareTransferIdentityHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSquareTransferIdentityHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:15:06.758364+00:00
-- url     : https://prove2.me/theorems/5f4b0b12-9868-5805-8247-be832acfbf46
-- title:
--   Norm Square Transfer Identity Holds
-- statement:
--   Definitions and structural lemmas for Norm Square Transfer Identity Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSquareTransferIdentityHolds.lean

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
end
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG


