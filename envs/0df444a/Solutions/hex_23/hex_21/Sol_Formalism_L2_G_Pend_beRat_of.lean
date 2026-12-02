-- Prove2me | solution 1 for Formalism.L2.G.Pend.beRat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:19:09.251529+00:00
-- url     : https://prove2.me/submissions/8d006eb6-627d-4107-9eb7-20417721a4a4

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_G_Pend_coefWf_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_22.hex_12.Thm_Formalism_MainNotions_J_be_subst
import Theorems.hex_cc.hex_65.Thm_Formalism_MainNotions_J_cc_pt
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
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (g : G1 p) (hex : PowerSeries.constantCoeff g.ex = 0)
    (hB : CoefWf (g.be (X 0) (X 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hE : CoefWf (g.ex : MvPowerSeries Unit ℂ_[p])) (e : K0 p) : BeRat g (k0ToC p e) := by
  obtain ⟨B0, hB0⟩ := (coefWf_iff _).1 hB
  obtain ⟨E0, hE0⟩ := (coefWf_iff _).1 hE
  have hE00 : PowerSeries.constantCoeff (E0 : PowerSeries (K0 p)) = 0 := by
    apply (k0ToC p).injective
    rw [map_zero, ← hex, ← hE0]
    rfl
  have h0 : ∀ i : Fin 2, constantCoeff (C e⁻¹ * X i : MvPowerSeries (Fin 2) (K0 p)) = 0 := by
    intro i
    rw [map_mul, constantCoeff_X, mul_zero]
  have h0' : ∀ i : Fin 2, constantCoeff (C (k0ToC p e)⁻¹ * X i : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := by
    intro i
    rw [map_mul, constantCoeff_X, mul_zero]
  let a : Fin 2 → MvPowerSeries (Fin 2) (K0 p) := fun i => PowerSeries.subst (C e⁻¹ * X i) (E0 : PowerSeries (K0 p))
  have ha0 : ∀ i, constantCoeff (a i) = 0 := fun i => PowerSeries.constantCoeff_subst_eq_zero (h0 i) _ hE00
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hai : ∀ i, map (k0ToC p) (a i) = g.pt (C (k0ToC p e)⁻¹ * X i) := by
    intro i
    show map (k0ToC p) (PowerSeries.subst _ _) = _
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (h0 i)), map_mul, map_C, map_X, map_inv₀]
    unfold G1.pt
    congr 1
  have hT : HasSubst (fun i : Fin 2 => g.pt (C (k0ToC p e)⁻¹ * X i : MvPowerSeries (Fin 2) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun i => cc_pt g hex (h0' i)
  refine ⟨subst a B0, ?_⟩
  rw [map_subst ha, hB0]
  simp only [hai]
  rw [be_subst g hex hT (constantCoeff_X 0) (constantCoeff_X 1), subst_X hT, subst_X hT]
  rfl
end Formalism.L2.G.Pend
