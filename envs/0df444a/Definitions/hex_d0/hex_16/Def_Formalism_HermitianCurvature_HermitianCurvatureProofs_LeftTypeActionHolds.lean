-- Prove2me | Definitions.hex_d0.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeActionHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeActionHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:36:46.100317+00:00
-- url     : https://prove2.me/theorems/d0164b32-9f2e-5aff-abbc-3144b59fba20
-- title:
--   Left Type Action Holds
-- statement:
--   Definitions and structural lemmas for Left Type Action Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftTypeActionHolds.lean

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_85.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftTypeAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace LeftTypeActionHermitianCurvature
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq]
  [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wp] {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)} {D : Set (Mx k r)} {J : Mx k r → (Wq →L[ℂ] Wp)} {i : Fin (r + 1)} {mm : ℕ∞}
end LeftTypeActionHermitianCurvature
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


