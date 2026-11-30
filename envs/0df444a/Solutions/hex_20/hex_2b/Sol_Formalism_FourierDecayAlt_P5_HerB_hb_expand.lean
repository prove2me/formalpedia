-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.hb_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:24:29.462371+00:00
-- url     : https://prove2.me/submissions/e282ffb2-3874-46a5-8c99-df418aca1993

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_c5.hex_dc.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_add_left
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_left
import Theorems.hex_6f.hex_1b.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_add_right
import Theorems.hex_51.hex_d3.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_right
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (u v : Fin m → ℂ) (s : ℂ) :
    herm H (u + s • v) (u + s • v) =
      herm H u u + star s * herm H u v + s * herm H v u + s * star s * herm H v v := by
  rw [hb_add_left, hb_add_right, hb_add_right, hb_smul_left, hb_smul_left, hb_smul_right,
    hb_smul_right]
  ring
end Formalism.FourierDecayAlt.P5.HerB
