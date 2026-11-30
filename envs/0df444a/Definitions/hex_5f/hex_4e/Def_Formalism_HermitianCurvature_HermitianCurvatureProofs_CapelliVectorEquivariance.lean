-- Prove2me | Definitions.hex_5f.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorEquivariance
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorEquivariance
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:26:05.251125+00:00
-- url     : https://prove2.me/theorems/5f4e027e-68cc-5f3e-890e-1995f209265b
-- title:
--   Capelli Vector Equivariance
-- statement:
--   Definitions and structural lemmas for Capelli Vector Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliVectorEquivariance.lean

import Definitions.hex_d7.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorFrame
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.TL
end Formalism.FourierDecayAlt.P


