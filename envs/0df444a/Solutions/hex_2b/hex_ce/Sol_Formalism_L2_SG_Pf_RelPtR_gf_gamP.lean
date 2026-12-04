-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelPtR.gf_gamP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:42:43.739645+00:00
-- url     : https://prove2.me/submissions/2844caa3-aed8-4a1b-aac6-73fb9d219198

import Mathlib
import Definitions.hex_28.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOfR
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Theorems.hex_b5.hex_82.Thm_Formalism_L2_SG_Pf_RelPtR_zhatO_gamP
import Theorems.hex_94.hex_d6.Thm_Formalism_L2_SG_Pf_RelPtR_normSq_dmin
import Theorems.hex_75.hex_75.Thm_Formalism_L2_SG_Pf_LTL_tz_zB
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelPtR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RelPtR
theorem _root_.solution (w : Point D.host.E (D.R.rS + 1)) (hw : ∃ g, Formalism.L2.SG.RealObj.IsPtRep X u u' w g)
    (τ : D.what₂.Tau) :
    Formalism.QuantumDeterminants.Gf D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u' τ) (Formalism.L2.SG.Pf.JointAmplitudePoints.gamP C u u' w τ) =
      Gpt (((D.mem u).A.T : ℕ) : ℝ) (((D.mem u').A.T : ℕ) : ℝ) (ptLoc D τ w) := by
  unfold Formalism.QuantumDeterminants.Gf Gpt
  rw [normSq_dmin, normSq_dmin, zhatO_gamP C u u' w hw τ, Formalism.L2.SG.Pf.LTL.tz_zB C u τ,
    Formalism.L2.SG.Pf.LTL.tz_zB C u' τ]
  rfl
end Formalism.L2.SG.Pf.RelPtR
