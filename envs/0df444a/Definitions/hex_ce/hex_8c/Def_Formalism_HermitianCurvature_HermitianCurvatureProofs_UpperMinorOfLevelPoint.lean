-- Prove2me | Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:47.665474+00:00
-- url     : https://prove2.me/theorems/ce8cd8cc-f58f-5a8d-b84d-9f149d23c577
-- title:
--   Upper Minor Of Level Point
-- statement:
--   Definitions and structural lemmas for Upper Minor Of Level Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section zfull
variable {j : ℕ}
end zfull
section point
variable {k r j : ℕ}
end point
end Formalism.FourierDecayAlt.P.LevelPointCoordinates


