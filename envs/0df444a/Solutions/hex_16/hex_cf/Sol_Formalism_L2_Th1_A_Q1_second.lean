-- Prove2me | solution 1 for Formalism.L2.Th1.A.Q1.second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:08.378728+00:00
-- url     : https://prove2.me/submissions/d4c3d470-e804-49ae-b5f5-116212ab5e0e

import Definitions.hex_3c.hex_a5.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementQ
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_f0.hex_fd.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DifferenceLinearCoeff
import Theorems.hex_5c.hex_44.Thm_Formalism_L2_Th1_A_Q1_X_cc
import Theorems.hex_66.hex_2f.Thm_Formalism_L2_Th1_A_Q1_difference_subst
import Theorems.hex_3c.hex_c7.Thm_Formalism_ELL_FormalGroupPointsHom_hasSubst2
import Theorems.hex_21.hex_28.Thm_Formalism_L2_Th1_A_CubeR_hasSubst2
import Theorems.hex_89.hex_d4.Thm_Formalism_L2_Th1_A_CubeR_iSer_cc
import Theorems.hex_bc.hex_4b.Thm_Formalism_L2_Th1_A_CubeR_iSer_subst_cc
import Theorems.hex_8d.hex_9f.Thm_Formalism_L2_Th1_A_Fgl2_fgl_symm
import Theorems.hex_b4.hex_9f.Thm_Formalism_L2_Th1_A_ZSer_iSer_cc
import Theorems.hex_a0.hex_40.Thm_Formalism_L2_Th1_A_iSerSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.Q1
open CubeR
local notation "cc" => MvPowerSeries.constantCoeff
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace Formalism.L2.Th1.A.Q1
theorem _root_.solution {n₁ : MvPowerSeries (Fin 2) R} (h : diff2 W = (U₁ - U₂) * n₁) :
    fgl W = (U₂ - (iSer W).subst (U₁ : MvPowerSeries (Fin 2) R))
      * n₁.subst ![(U₂ : MvPowerSeries (Fin 2) R), (iSer W).subst (U₁ : MvPowerSeries (Fin 2) R)] := by
  have hi := iSer_subst_cc W (X_cc (R := R) 0)
  have hs := hasSubst2 (X_cc (R := R) 1) hi
  have h1 := congrArg (MvPowerSeries.subst
    ![(U₂ : MvPowerSeries (Fin 2) R), (iSer W).subst (U₁ : MvPowerSeries (Fin 2) R)]) h
  rw [difference_subst W (X_cc 1) hi, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_sub hs,
    MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
    ← PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (iSer_cc W)) (HasSubst.X 0),
    (iSerSpec R W).2.2.1, PowerSeries.subst_X (HasSubst.X 0)] at h1
  rw [Fgl2.fgl_symm W]
  exact h1
end Formalism.L2.Th1.A.Q1
