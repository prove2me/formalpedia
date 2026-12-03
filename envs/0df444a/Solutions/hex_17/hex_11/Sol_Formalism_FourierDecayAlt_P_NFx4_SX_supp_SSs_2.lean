-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_SSs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:04:06.37141+00:00
-- url     : https://prove2.me/submissions/7d2c5905-4054-46d9-878c-4b5108dc8426

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_02.hex_39.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_neg
import Theorems.hex_fb.hex_f1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_P_SSs_P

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
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (l : ℕ) : Supp d.κ (-ee l) (star (d.SS l)) := by
  intro ρ σ h; rw [P_SSs_P hd, if_neg]; intro h'; exact h (off_neg (off_of_up h'))
end Formalism.FourierDecayAlt.P.NFx4.SX
