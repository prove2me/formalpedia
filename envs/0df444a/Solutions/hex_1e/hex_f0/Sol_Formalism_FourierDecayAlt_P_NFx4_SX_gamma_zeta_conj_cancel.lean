-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.gamma_zeta_conj_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:25.846446+00:00
-- url     : https://prove2.me/submissions/968c8040-1d99-4424-9d20-5ecc54f13cce

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_b6.hex_c6.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_zG
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_5c.hex_97.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_GGi__f063422c62c3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution : L.GG * (L.GG * (L.ζ * (L.GGi * (L.ζb * L.GGi)))) = L.ζ * L.ζb := by
  rw [← mul_assoc L.GG L.ζ, ← zG, mul_assoc, GGi', ← mul_assoc, ← zG, mul_assoc, M3]
end Formalism.FourierDecayAlt.P.NFx4.SX
