-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinLoc.invOn_muHl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:39:49.353841+00:00
-- url     : https://prove2.me/submissions/0cf8edf3-8433-46cc-8ce5-9b25ec1ca0af

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Theorems.hex_c5.hex_fc.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_emb
import Theorems.hex_17.hex_6a.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_lmul
import Theorems.hex_62.hex_64.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_muHl
import Theorems.hex_02.hex_82.Thm_Formalism_L2_SG_Pf_AmpWinLoc_sf_muHl
import Theorems.hex_47.hex_e5.Thm_Formalism_L2_SG_Pf_AmpWinLoc_hDict
import Theorems.hex_92.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_lmulM
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_SG_Pf_WFL_measurable_lmulM
import Theorems.hex_f7.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_measurable_lmulM
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants
  Formalism.L2.SG.Pf.Choice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWinLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.L2.SG.Pf.AmpWinLoc
theorem _root_.solution : QPK.InvOn (muHl C u τ (vOf X τ)) (Formalism.L2.SG.Pf.WuDec.Hloc X u (vOf X τ)) := by
  have he := eT_emb C τ (vOf X τ)
  obtain ⟨hsf, hne, hcon, hinv⟩ := C.muW_haar u τ
  have hmap := map_muHl C u τ
  refine ⟨sf_muHl C u τ, fun h0 => hne (by rw [← hmap, h0, Measure.map_zero]), ?_, ?_⟩
  · rw [muHl, he.comap_apply]
    refine measure_mono_null ?_ hcon
    rintro _ ⟨γ, hγ, rfl⟩
    exact fun hm => hγ ((hDict C u τ γ).1 hm)
  · intro s hs
    rw [← he.comap_map ((muHl C u τ (vOf X τ)).map (fun x => s * x)),
      Measure.map_map he.measurable (measurable_const_mul s), eT_lmul,
      ← Measure.map_map (Formalism.L2.SG.Pf.WFL.measurable_lmulM _) he.measurable, hmap]
    have hs' : Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) s ∈ UWset D.R.k D.R.rS (zB X (C.Qi τ) u τ) :=
      (hDict C u τ s).2 hs
    rw [hinv _ hs']
    rfl
end Formalism.L2.SG.Pf.AmpWinLoc
