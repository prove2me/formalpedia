-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.model_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:54:03.342902+00:00
-- url     : https://prove2.me/submissions/4540704e-63a2-4a91-97cd-667e234ef449

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_6b.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nab
import Theorems.hex_a9.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nabs
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap
import Theorems.hex_5c.hex_38.Thm_Formalism_FourierDecayAlt_P_shift_norm_relation
import Theorems.hex_11.hex_84.Thm_Formalism_FourierDecayAlt_P_shift_shift_relation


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
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hP : P.OK) (L : R.LevelData (M.A P) P.r) (hL : M.IsModelLevel P L) : Hyp (dM P L) := by
  obtain ⟨-, -, -, -, -, -, hz, -, hzb, -, hG, hGi, hn, hns, -⟩ := hL
  refine ⟨fun f => Formalism.FourierDecayAlt.P.Mx7.star_kap P f, fun f => ?_, fun l f g h => Formalism.FourierDecayAlt.P.shift_shift_relation P l f g h,
    fun l hl => (Formalism.FourierDecayAlt.P.shift_norm_relation P hP l hl).1⟩
  show Commute (M.kap P f) L.nab ∧ Commute (M.kap P f) L.nabs ∧ Commute (M.kap P f) L.ζ ∧
    Commute (M.kap P f) L.ζb ∧ Commute (M.kap P f) L.GG ∧ Commute (M.kap P f) L.GGi
  rw [hz, hzb, hG, hGi, hn, hns]
  exact ⟨Formalism.FourierDecayAlt.P.Mx7.kap_comm_nab P f, Formalism.FourierDecayAlt.P.Mx7.kap_comm_nabs P f, Formalism.FourierDecayAlt.P.Mx7.kap_comm_sc P f _,
    Formalism.FourierDecayAlt.P.Mx7.kap_comm_sc P f _, Formalism.FourierDecayAlt.P.Mx7.kap_comm_sc P f _, Formalism.FourierDecayAlt.P.Mx7.kap_comm_sc P f _⟩
end Formalism.FourierDecayAlt.P.NFx4.SX
