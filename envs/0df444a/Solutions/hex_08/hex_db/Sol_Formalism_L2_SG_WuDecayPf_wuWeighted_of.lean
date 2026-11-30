-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.wuWeighted_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:41.652993+00:00
-- url     : https://prove2.me/submissions/a91a426c-0649-4da7-8eb2-706bec570c9a

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_a2.hex_5f.Thm_Formalism_L2_SG_WuDecayPf_weight_exponent_nonneg
import Theorems.hex_01.hex_34.Thm_Formalism_L2_SG_WuDecayPf_weighted_global
import Theorems.hex_31.hex_e4.Thm_Formalism_L2_SG_WuDecayPf_nuInf_nonneg
import Theorems.hex_df.hex_bb.Thm_Formalism_L2_SG_WuDecayPf_nuInf_le
import Theorems.hex_9f.hex_ec.Thm_Formalism_L2_SG_WuDecayPf_mX_continuous
import Theorems.hex_45.hex_ed.Thm_Formalism_L2_SG_WuDecayPf_normInf_continuous
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (u : D.what₂.Word) (hD : WuDom X u) (hS : MuSOn X u) (hC : CoefWeighted X) :
    WuWeighted X u := by
  obtain ⟨C, x0, hCt, hb⟩ := hD
  set F : X.B.I.Ginf → ℝ≥0∞ := fun y => ‖mX X (x0⁻¹ * y)‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) with hFdef
  have hFm : Measurable F := by
    have h1 : Measurable fun y : X.B.I.Ginf => ‖mX X (x0⁻¹ * y)‖ₑ :=
      (continuous_enorm.comp ((mX_continuous X).comp (continuous_const_mul x0⁻¹))).measurable
    have h2 : Measurable fun y : X.B.I.Ginf => ENNReal.ofReal (normInf X y ^ N1 X) :=
      (ENNReal.continuous_ofReal.comp
        ((normInf_continuous X).rpow_const fun _ => Or.inr (weight_exponent_nonneg X))).measurable
    exact h1.mul h2
  have hpt : ∀ x, ‖X.Wu u x‖ₑ * ENNReal.ofReal (nuInf X u x ^ N1 X) ≤ C * ∫⁻ s, F (s * x) ∂(muS X u) := by
    intro x
    calc ‖X.Wu u x‖ₑ * ENNReal.ofReal (nuInf X u x ^ N1 X)
        ≤ (C * ∫⁻ s, ‖mX X (x0⁻¹ * (s * x))‖ₑ ∂(muS X u)) * ENNReal.ofReal (nuInf X u x ^ N1 X) :=
          by gcongr; exact hb x
      _ = C * ∫⁻ s, ‖mX X (x0⁻¹ * (s * x))‖ₑ * ENNReal.ofReal (nuInf X u x ^ N1 X) ∂(muS X u) := by
          rw [mul_assoc, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ C * ∫⁻ s, F (s * x) ∂(muS X u) := by
          gcongr C * ?_
          refine lintegral_mono_ae ?_
          filter_upwards [hS] with s hs
          simp only [hFdef]
          gcongr _ * ?_
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (nuInf_nonneg X u x) (nuInf_le X u x s hs) (weight_exponent_nonneg X))
  unfold WuWeighted
  calc ∫⁻ x, ‖X.Wu u x‖ₑ * ENNReal.ofReal (nuInf X u x ^ N1 X) ∂(X.nuQ u)
      ≤ ∫⁻ x, C * ∫⁻ s, F (s * x) ∂(muS X u) ∂(X.nuQ u) := lintegral_mono hpt
    _ = C * ∫⁻ x, ∫⁻ s, F (s * x) ∂(muS X u) ∂(X.nuQ u) := lintegral_const_mul' _ _ hCt
    _ = C * ∫⁻ y, F y ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by rw [X.nuQ_weil u F hFm]
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCt) (weighted_global X hC x0)
end Formalism.L2.SG.WuDecayPf
