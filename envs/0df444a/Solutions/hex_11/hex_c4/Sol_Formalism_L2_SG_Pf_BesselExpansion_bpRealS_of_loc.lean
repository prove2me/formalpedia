-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.bpRealS_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:27.432021+00:00
-- url     : https://prove2.me/submissions/ed35de1f-07c6-4b4c-b1f2-899bf4e0520c

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Theorems.hex_d0.hex_20.Thm_Formalism_L2_SG_Pf_BesselExpansion_frame_bounds
import Theorems.hex_03.hex_8c.Thm_Formalism_L2_SG_Pf_BesselExpansion_ch_nonneg
import Theorems.hex_ed.hex_19.Thm_Formalism_L2_SG_Pf_BesselExpansion_bound_at
import Theorems.hex_47.hex_66.Thm_Formalism_L2_SG_Pf_BesselExpansion_cost_step
import Theorems.hex_6c.hex_3e.Thm_Formalism_MainNotions_S_Pv_Frames_GPoint_turnPt
import Theorems.hex_f4.hex_4b.Thm_Formalism_MainNotions_S_Pv_Frames_ptWeight_turnPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {Ch Cg dist dinf C CA : ℝ} {A e : ℕ} (hCg : 2 ≤ Cg) (he : 4 ≤ e)
    (hA : (A : ℝ) ≤ CA * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) (h : BpLocS D Ch Cg dist dinf A C e) :
    BpRealS D Ch Cg dist dinf A (C + (3 + Ch) * CA) e := by
  intro T T' b v L f μsec hok γ hγ
  have hb := bound_at (C := C) (A := A) (e := e) hCg hok.1 γ hγ (turnPt (ptLoc D v γ)) (GPoint_turnPt _ _ _)
    (by unfold nLoc; exact ptWeight_turnPt _ _ _ _ _) (h T T' b v L f μsec hok _)
  refine hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact cost_step (frame_bounds hCg hok.1).1 (ch_nonneg hCg hok.1) he hA
end Formalism.L2.SG.Pf.BesselExpansion
