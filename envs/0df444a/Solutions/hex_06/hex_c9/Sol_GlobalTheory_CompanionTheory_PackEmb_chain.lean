-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PackEmb.chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:17:32.613151+00:00
-- url     : https://prove2.me/submissions/0ee10146-529b-4e31-b6f5-9e91786dd2ad

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
import Theorems.hex_19.hex_e5.Thm_GlobalTheory_CompanionTheory_PackEmb_logcurve
import Theorems.hex_20.hex_23.Thm_GlobalTheory_CompanionTheory_PackEmb_frechet
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_33.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_slm_Ji_inUJ
import Theorems.hex_d0.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_slm_Ji_mul
import Theorems.hex_7e.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_slm_hd_iff
import Theorems.hex_fb.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_slm_hd_mul
import Theorems.hex_c1.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_slm_inUJ_mul
import Theorems.hex_ed.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_slm_mul_Ji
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open Finset Matrix MeasureTheory
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}
open Filter Topology Asymptotics Set
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.PackEmb
theorem _root_.solution {X : GMod n} {c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)} (hR : RightOK ε X c)
    (hC : ContOK ε X c) (u : X.V) {cv : ℝ → Matrix (Fin n) (Fin n) ℂ} {cv' : Matrix (Fin n) (Fin n) ℂ} {s0 : ℝ}
    (hc : HasDerivAt cv cv' s0) (hcU : ∀ᶠ s in 𝓝 s0, Formalism.REAL.inUJ ε (cv s)) :
    HasDerivAt (fun s => c u (cv s))
      (∑ a, ∑ b, (slmJi ε (cv s0) * cv') a b * c (X.E a b u) (cv s0)) s0 := by
  have hg : Formalism.REAL.inUJ ε (cv s0) := hcU.self_of_nhds
  set g := cv s0 with hgdef
  have hmd : HasDerivAt (fun s => slmJi ε g * cv s) (slmJi ε g * cv') s0 := by
    have h := slm_hd_mul (hasDerivAt_const s0 (slmJi ε g)) hc
    simpa using h
  obtain ⟨Y, hY, hY0, hYe⟩ := logcurve n ε (fun s => slmJi ε g * cv s) (slmJi ε g * cv') s0
    (slm_hd_iff.mp hmd) (slm_Ji_mul hg) (by
      filter_upwards [hcU] with s hs
      exact slm_inUJ_mul (slm_Ji_inUJ hg) hs)
  set A : Fin n → Fin n → ℂ := fun a b => c (X.E a b u) g with hA
  have hT : ∀ Z : Matrix (Fin n) (Fin n) ℂ, c (∑ a, ∑ b, Z a b • X.E a b u) g = ∑ a, ∑ b, Z a b * A a b := by
    intro Z
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hA]
  have hTd : HasDerivAt (fun s => ∑ a, ∑ b, Y s a b * A a b) (∑ a, ∑ b, (slmJi ε g * cv') a b * A a b) s0 :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hY a b).mul_const (A a b)
  set R : ℝ → ℂ := fun s => c u (g * NormedSpace.exp (Y s)) - c u g - ∑ a, ∑ b, Y s a b * A a b with hRdef
  have hYt : ∀ a b, Tendsto (fun s => Y s a b) (𝓝 s0) (𝓝 0) := fun a b => by
    have := (hY a b).continuousAt.tendsto
    simpa [hY0] using this
  have hRo : R =o[𝓝 s0] (fun s => ∑ a, ∑ b, ‖Y s a b‖) := by
    rw [isLittleO_iff]
    intro η hη
    obtain ⟨δ, hδ, hF⟩ := frechet n ε X c hR hC u g hg η hη
    have hsm : ∀ᶠ s in 𝓝 s0, ∀ a b, ‖Y s a b‖ < δ := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      have := (hYt a b).norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds hδ)
    filter_upwards [hsm, hYe] with s h1 h2
    have h3 := hF (Y s) h2.1 h1
    rw [hT] at h3
    have hN : 0 ≤ ∑ a, ∑ b, ‖Y s a b‖ := by positivity
    rw [Real.norm_of_nonneg hN]
    exact h3
  have hNO : (fun s => ∑ a, ∑ b, ‖Y s a b‖) =O[𝓝 s0] (fun s => s - s0) := by
    apply IsBigO.fun_sum
    intro a _
    apply IsBigO.fun_sum
    intro b _
    have h := (hY a b).isBigO_sub
    simp only [hY0, Matrix.zero_apply, sub_zero] at h
    exact h.norm_left
  have hR0 : HasDerivAt R 0 s0 := by
    rw [hasDerivAt_iff_isLittleO]
    have h0 : R s0 = 0 := by simp [hRdef, hY0, NormedSpace.exp_zero]
    simp only [h0, sub_zero, smul_zero]
    exact hRo.trans_isBigO hNO
  have hev : (fun s => c u (cv s)) =ᶠ[𝓝 s0] fun s => R s + c u g + ∑ a, ∑ b, Y s a b * A a b := by
    filter_upwards [hYe] with s hs
    have h2 : cv s = g * NormedSpace.exp (Y s) := by
      rw [hs.2, ← Matrix.mul_assoc, slm_mul_Ji hg, Matrix.one_mul]
    simp only [hRdef]
    rw [← h2]
    ring
  have hD := (hR0.add_const (c u g)).add hTd
  exact (hD.congr_of_eventuallyEq hev).congr_deriv (by simp [hA])
end GlobalTheory.CompanionTheory.PackEmb
