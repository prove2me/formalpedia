-- Prove2me | solution 1 for Formalism.MainNotions.dGamSize_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:25.094397+00:00
-- url     : https://prove2.me/submissions/c44d3602-9416-4b3f-84b2-396ffcb73220

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Theorems.hex_fe.hex_8e.Thm_Formalism_MainNotions_log_minkM_fN
import Theorems.hex_f4.hex_cb.Thm_Formalism_BasicNotions_minkM_pos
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
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : DGamDvdF Fm) : DGamSize Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨12, x0, fun x hx i u => le_trans ?_ (log_minkM_fN _)⟩
  have hp := minkM_pos (2 * (Fm.D x i).R.f * (Fm.D x i).R.N (Fm.D x i).R.m)
  have hd := h x hx i u
  have h0 : 0 < ((Fm.D x i).mem u).C.DGam := Nat.pos_of_dvd_of_pos hd hp
  exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.le_of_dvd hp hd)
end Formalism.MainNotions
