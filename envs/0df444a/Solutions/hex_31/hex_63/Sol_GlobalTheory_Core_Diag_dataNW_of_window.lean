-- Prove2me | solution 1 for GlobalTheory.Core.Diag.dataNW_of_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:26.643621+00:00
-- url     : https://prove2.me/submissions/98bbd61f-c081-4bac-bfc3-45041674bfe1

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_6a.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_Dstar_pos
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
namespace GlobalTheory.Core.Diag
theorem _root_.solution {D : D7} {C0 : ℝ} (h3 : 1 ≤ C0) (hd : StandingNumericalData D C0) : GlobalTheory.Core.Deg.DataNW D := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, w, r⟩ := hd
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun u => ?_, r⟩
  have hG : (0 : ℝ) < (D.mem u).A.GamP := lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have hD : 0 < D.what₂.Dstar := D.Dstar_eq u ▸ (D.mem u).A.Dstar_pos
  have h0 : (0 : ℝ) < (D.mem u).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar / C0 :=
    div_pos (mul_pos (zpow_pos hG _) hD) (by linarith)
  have := lt_of_lt_of_le h0 (w u).1
  exact_mod_cast this
end GlobalTheory.Core.Diag
