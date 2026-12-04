-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.HM.householder_measurability_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:27.533572+00:00
-- url     : https://prove2.me/submissions/c3148733-d38c-439f-9ced-01e9019c8304

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_f3.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_hh_mem
import Theorems.hex_c7.hex_be.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_hh_apply
import Theorems.hex_80.hex_02.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_hh_meas
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM Formalism.FourierDecayAlt.P.CutBP.TNM.HM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P5.HerB
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
theorem _root_.solution : HouseMeas := by
  intro k r z e hz hzn he hez hee
  have hzz : herm (Hpk k r) z z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hzn; exact lt_irrefl _ hzn
  exact ⟨hh k r z e, hh_meas z e, hh_mem hz hzz he hez, fun u hu huz _ =>
    ⟨sC k r z e u, hh_apply hz hzn he hez hee hu huz⟩⟩
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM
