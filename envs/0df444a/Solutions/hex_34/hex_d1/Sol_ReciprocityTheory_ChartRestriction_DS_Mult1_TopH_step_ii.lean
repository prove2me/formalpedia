-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.step_ii
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:41.037065+00:00
-- url     : https://prove2.me/submissions/fd51a79f-6f71-4024-b2ac-c9d04e2ec176

import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Definitions.hex_a2.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntIntegrableOf
import Theorems.hex_ca.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_joint_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_G
import Theorems.hex_7d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_dd_mem
import Theorems.hex_0a.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sigInt_integrable
import Theorems.hex_fa.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_mem_vfl
import Theorems.hex_31.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_w_mem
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hGN : GNIntSharp)
    (ha0 : 0 ≤ X.a) {d b Cl : ℝ} (hd : 0 < d) (hCl0 : 0 ≤ Cl) (hab : AB k r ≤ X.a - b) (Λ : X.Hs → ℂ)
    (hlm : AEStronglyMeasurable (fun y : Mt k r => Λ (X.σ (Matrix.of y) X.w)) D.μG)
    (hCl : ∀ y ∈ GV k r, ‖Λ (X.σ y X.w)‖ ≤ Cl * gN y ^ b)
    (hR : ∀ u ∈ Vfl X, Λ u = (d : ℂ) *
      ∫ y : Mt k r, ⟪X.σ (Matrix.of y) X.w, u⟫_ℂ * Λ (X.σ (Matrix.of y) X.w) ∂D.μG)
    {φ : Mat k r → ℂ} (hφ : IsTestG φ) :
    ∫ x : Mt k r, φ (Matrix.of x) * Λ (X.σ (Matrix.of x) X.w) ∂D.μG = Λ (sigInt D X φ X.w) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have sG := (⟨fun K hK => D.haarG.finite_compact K hK⟩ : IsFiniteMeasureOnCompacts D.μG)
  have hint := sigInt_integrable D X hφ
  have hc : ∀ y : Mt k r, ⟪X.σ (Matrix.of y) X.w, sigInt D X φ X.w⟫_ℂ =
      ∫ x : Mt k r, φ (Matrix.of x) * ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ ∂D.μG := by
    intro y
    unfold sigInt
    rw [← integral_inner hint]
    simp only [inner_smul_right]
  have hFi := joint_int D X hGN ha0 hCl0 hab Λ hlm hCl hφ
  have e1 : Λ (sigInt D X φ X.w) = (d : ℂ) * ∫ y : Mt k r, (∫ x : Mt k r, φ (Matrix.of x) *
      ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ ∂D.μG) * Λ (X.σ (Matrix.of y) X.w) ∂D.μG := by
    rw [hR _ (dd_mem D X ha0 hφ)]
    simp only [hc]
  have e2 : ∀ y : Mt k r, (∫ x : Mt k r, φ (Matrix.of x) *
        ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ ∂D.μG) * Λ (X.σ (Matrix.of y) X.w) =
      ∫ x : Mt k r, φ (Matrix.of x) * ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ *
        Λ (X.σ (Matrix.of y) X.w) ∂D.μG := fun y => (integral_mul_const _ _).symm
  have e3 := integral_integral_swap (μ := D.μG) (ν := D.μG) (f := fun y x : Mt k r => φ (Matrix.of x) *
      ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ * Λ (X.σ (Matrix.of y) X.w)) hFi
  have e4 : ∀ᵐ x ∂D.μG, ∫ y : Mt k r, φ (Matrix.of x) * ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ *
        Λ (X.σ (Matrix.of y) X.w) ∂D.μG = φ (Matrix.of x) * Λ (X.σ (Matrix.of x) X.w) / d := by
    filter_upwards [ae_G D] with x hx
    have hx' := hR _ (sig_mem_vfl X ha0 hx (w_mem X))
    have e5 : ∀ y : Mt k r, φ (Matrix.of x) * ⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ *
        Λ (X.σ (Matrix.of y) X.w) = φ (Matrix.of x) * (⟪X.σ (Matrix.of y) X.w, X.σ (Matrix.of x) X.w⟫_ℂ *
        Λ (X.σ (Matrix.of y) X.w)) := fun y => mul_assoc _ _ _
    simp only [e5]
    rw [integral_const_mul, hx']
    field_simp
  rw [e1]
  simp only [e2]
  rw [e3, integral_congr_ae e4, integral_div]
  field_simp
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
