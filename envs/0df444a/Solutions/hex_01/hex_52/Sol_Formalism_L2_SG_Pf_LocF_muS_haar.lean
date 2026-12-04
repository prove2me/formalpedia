-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.muS_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:42:47.503151+00:00
-- url     : https://prove2.me/submissions/a0bd338a-a20f-4a98-8522-d78b0009b7e3

import Mathlib
import Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_a0.hex_7a.Thm_Formalism_L2_SG_Pf_Choice_isHaarOn_muS
import Theorems.hex_a8.hex_6e.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_top
import Theorems.hex_28.hex_bf.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_zero
import Theorems.hex_67.hex_dd.Thm_Formalism_L2_SG_Pf_WuBL_theta_pos
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ)) (muS (C.muW u τ) (muNB D θ)) := by
  have hθ := Formalism.L2.SG.Pf.WuBL.theta_pos C u τ
  obtain ⟨hz, hTz⟩ := zTr C u τ
  have hT : 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by rw [hTz]; exact Tr_pos D u
  exact isHaarOn_muS hz hT (C.muW_haar u τ) (C.muW_one u τ) (kapN_ne_zero D hθ) (kapN_ne_top D θ)
end Formalism.L2.SG.Pf.LocF
