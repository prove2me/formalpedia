-- Prove2me | Definitions.hex_f0.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UInvZeroAt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_UInvZeroAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:53:15.075064+00:00
-- url     : https://prove2.me/theorems/f0873c21-fd9a-5519-ba31-a0e4ce50cf6b
-- title:
--   UInv Zero At
-- statement:
--   Definitions and structural lemmas for UInv Zero At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UInvZeroAt.lean

import Definitions.hex_c0.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismLevels
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBFV
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
section Supp
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end Supp
end Formalism.FourierDecayAlt.P.PBFV


