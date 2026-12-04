-- Prove2me | Definitions.hex_f3.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSALoc
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSALoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:00:40.79774+00:00
-- url     : https://prove2.me/theorems/f36294b4-12f2-5767-a128-f9b90950036f
-- title:
--   Cut SERDSALoc
-- statement:
--   Definitions and structural lemmas for Cut SERDSALoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSALoc.lean

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Theorems.hex_32.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdLoc_loc
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_42.hex_3b.Thm_UpperTheory_Reformulated_B_Qe25_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants
section loc
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end loc
end Formalism.FourierDecayAlt.P.CutSE


