-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.M8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:13:33.120486+00:00
-- url     : https://prove2.me/submissions/d1bdfb27-e712-4870-ba85-86e6be3e454c

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_42.hex_26.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_zbG
import Theorems.hex_3f.hex_08.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_zzb
import Theorems.hex_21.hex_73.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M6
import Theorems.hex_86.hex_76.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_GiG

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
theorem _root_.solution : L.GG * (L.ζb * (L.GGi * (L.GG * (L.ζ * L.GGi)))) = L.ζ * L.ζb := by
  rw [GiG, ← mul_assoc, ← zbG, mul_assoc, M6, zzb]
end Formalism.FourierDecayAlt.P.NFx4.SX
