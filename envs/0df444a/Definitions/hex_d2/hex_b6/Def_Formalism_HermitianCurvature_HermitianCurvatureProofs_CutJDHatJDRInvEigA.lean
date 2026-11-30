-- Prove2me | Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:52:24.478236+00:00
-- url     : https://prove2.me/theorems/d2b6927f-d179-51c1-b46a-105cf8477f3a
-- title:
--   Cut JDHat JDRInv Eig A
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDRInv Eig A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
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
namespace Formalism.FourierDecayAlt.P.CutMP.InvEigA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
def e0A (k r : ℕ) (p : Fin (r + k + 1)) : Fin (2 * r + k + 1) := ⟨p.val, by have := p.isLt; omega⟩
variable {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r}
end Formalism.FourierDecayAlt.P.CutMP.InvEigA


