-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinLoc.map_mulMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:35.982161+00:00
-- url     : https://prove2.me/submissions/dd387d2c-2210-4110-bfa1-68fc19db8359

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Theorems.hex_c5.hex_fc.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_emb
import Theorems.hex_88.hex_8f.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_mul
import Theorems.hex_fe.hex_05.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_muNl
import Theorems.hex_62.hex_64.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_muHl
import Theorems.hex_86.hex_b2.Thm_Formalism_L2_SG_Pf_AmpWinLoc_sf_muNl
import Theorems.hex_02.hex_82.Thm_Formalism_L2_SG_Pf_AmpWinLoc_sf_muHl
import Theorems.hex_c9.hex_45.Thm_Formalism_L2_SG_Pf_Choice_measurable_mulF
import Theorems.hex_67.hex_dd.Thm_Formalism_L2_SG_Pf_WuBL_theta_pos
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
theorem _root_.solution :
    (QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ))).map (eT C τ (vOf X τ)) = Mb C u τ := by
  have he := eT_emb C τ (vOf X τ)
  have hθ := Formalism.L2.SG.Pf.WuBL.theta_pos C u τ
  have := sf_muNl C τ hθ
  have := sf_muHl C u τ
  have hF : Measurable fun p : Mt D.R.k D.R.rS × Mt D.R.k D.R.rS =>
      (Matrix.of.symm (Matrix.of p.1 * Matrix.of p.2) : Mt D.R.k D.R.rS) := Formalism.L2.SG.Pf.Choice.measurable_mulF
  have hcomm : eT C τ (vOf X τ) ∘ (fun p : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) × Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) => p.1 * p.2) =
      (fun p : Mt D.R.k D.R.rS × Mt D.R.k D.R.rS => (Matrix.of.symm (Matrix.of p.1 * Matrix.of p.2) : Mt D.R.k D.R.rS)) ∘
        Prod.map (eT C τ (vOf X τ)) (eT C τ (vOf X τ)) := by
    funext p
    exact eT_mul C τ (vOf X τ) p.1 p.2
  rw [QPK.mulMap, Measure.map_map he.measurable measurable_mul, hcomm,
    ← Measure.map_map hF (he.measurable.prodMap he.measurable),
    ← Measure.map_prod_map _ _ he.measurable he.measurable, map_muNl C τ hθ, map_muHl C u τ]
  rfl
end Formalism.L2.SG.Pf.AmpWinLoc
