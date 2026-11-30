-- Prove2me | Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:21:42.00339+00:00
-- url     : https://prove2.me/theorems/8361ba00-cd39-4fda-ae39-feafb9109653
-- title:
--   Lie List Products
-- statement:
--   Definitions and structural lemmas for Lie List Products, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieListProducts.lean

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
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
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace LieListProducts
section Lie
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
end Lie
end LieListProducts
namespace LieListProducts
end LieListProducts
end Formalism.FourierDecayAlt.P


