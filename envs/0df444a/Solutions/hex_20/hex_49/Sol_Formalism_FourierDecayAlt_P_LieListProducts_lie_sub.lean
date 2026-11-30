-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieListProducts.lie_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:59:15.116052+00:00
-- url     : https://prove2.me/submissions/ad0bdeb1-acfb-4a35-bfa0-bed47919c583

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Theorems.hex_74.hex_22.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_add
import Theorems.hex_da.hex_a5.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_smul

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieListProducts
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.LieListProducts
theorem _root_.solution {X Y : Mx k r} (hX : InLieW k r z X) (hY : InLieW k r z Y) : InLieW k r z (X - Y) := by
  have := lie_add hX (lie_smul hY (-1))
  simpa [sub_eq_add_neg] using this
end Formalism.FourierDecayAlt.P.LieListProducts
