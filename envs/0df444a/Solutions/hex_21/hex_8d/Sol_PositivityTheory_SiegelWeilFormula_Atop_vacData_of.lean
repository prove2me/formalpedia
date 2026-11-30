-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Atop.vacData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:37.464563+00:00
-- url     : https://prove2.me/submissions/61187787-d6ef-4a8b-a2c7-c99b8f719a7b

import Mathlib
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_2e.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_VacDataOf
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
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
open Set Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Atop
namespace PositivityTheory.SiegelWeilFormula.Atop
theorem _root_.solution {G : Type} [TopologicalSpace G] (h : ℂ → G → ℂ) (s₀ : ℂ) (v : G → ℂ)
    (U : Set ℂ) (p : Polynomial ℂ) (Ê : ℂ → G → ℂ) (t : ℝ) (hU : IsOpen U) (hR : IsRightDomain U) (hs : s₀ ∈ U)
    (hp : p ≠ 0) (hd : ∀ g, DifferentiableOn ℂ (Ê · g) U)
    (hc : ContinuousOn (fun y : ℂ × G => Ê y.1 y.2) (U ×ˢ Set.univ))
    (he : ∀ z : ℂ, t < z.re → ∀ g, Ê z g = p.eval z * h z g) (hv : ∀ g, HolValueAt (h · g) s₀ (v g)) :
    ∃ (r : ℝ) (F : ℂ → G → ℂ), 0 < r ∧ ContinuousOn (fun y : ℂ × G => F y.1 y.2) (Metric.ball s₀ r ×ˢ Set.univ) ∧
      (∀ g, DifferentiableOn ℂ (F · g) (Metric.ball s₀ r)) ∧ (∀ g, F s₀ g = v g) ∧
      ∀ g, ∀ z ∈ Metric.ball s₀ r, HolValueAt (h · g) z (F z g) := by
  classical

  set S := p.roots.toFinset with hS
  have hroot : ∀ z, p.eval z = 0 → z ∈ S := fun z hz => by
    rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hz
  set σ₁ : ℝ := |t| + ∑ a ∈ S, |a.re| with hσ₁
  have hright : ∀ z : ℂ, σ₁ < z.re → t < z.re ∧ p.eval z ≠ 0 := by
    intro z hz
    have h0 : 0 ≤ ∑ a ∈ S, |a.re| := Finset.sum_nonneg fun a _ => abs_nonneg _
    have ht := le_abs_self t
    refine ⟨by linarith, fun h0' => ?_⟩
    have hz' : |z.re| ≤ ∑ a ∈ S, |a.re| :=
      Finset.single_le_sum (f := fun a : ℂ => |a.re|) (fun a _ => abs_nonneg _) (hroot z h0')
    have := le_abs_self z.re
    linarith [abs_nonneg t]

  set Q : ℂ → G → ℂ := fun z g => Ê z g / p.eval z with hQ
  have hpan : ∀ z, AnalyticAt ℂ (fun z => p.eval z) z := fun z => p.differentiable.analyticAt z
  have hmer : ∀ g, IsMerExt (h · g) U (Q · g) := by
    intro g
    refine ⟨hR, fun z hz => ?_, ⟨σ₁, fun z hz => ?_⟩⟩
    · exact (((hd g).analyticAt (hU.mem_nhds hz)).meromorphicAt).div (hpan z).meromorphicAt
    · obtain ⟨h1, h2⟩ := hright z hz
      show Ê z g / p.eval z = h z g
      rw [he z h1 g, mul_div_cancel_left₀ _ h2]
  have hext : ∀ g z, z ∈ U → IsExtAt (h · g) z (Q · g) := fun g z hz => ⟨U, hz, hmer g⟩
  have htend : ∀ g, Tendsto (Q · g) (𝓝[≠] s₀) (𝓝 (v g)) := fun g => (hext g s₀ hs).holValueAt_iff.1 (hv g)

  have hnhds : U ∩ ((((S.erase s₀ : Finset ℂ) : Set ℂ))ᶜ) ∈ 𝓝 s₀ :=
    Filter.inter_mem (hU.mem_nhds hs) ((Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hbU : ∀ z ∈ Metric.ball s₀ r₁, z ∈ U := fun z hz => (hball hz).1
  have hbp : ∀ z ∈ Metric.ball s₀ r₁, z ≠ s₀ → p.eval z ≠ 0 := fun z hz hne h0 =>
    (hball hz).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hroot z h0⟩))
  have hQd : ∀ g, ∀ z ∈ Metric.ball s₀ r₁, z ≠ s₀ → DifferentiableAt ℂ (Q · g) z := fun g z hz hne =>
    ((hd g).differentiableAt (hU.mem_nhds (hbU z hz))).div (p.differentiable z) (hbp z hz hne)

  set F : ℂ → G → ℂ := fun z g => Function.update (fun w => Q w g) s₀ (v g) z with hF
  have hFQ : ∀ g z, z ≠ s₀ → F z g = Q z g := fun g z hne => by
    show Function.update (fun w => Q w g) s₀ (v g) z = Q z g
    exact Function.update_of_ne hne _ _
  have hFs : ∀ g, F s₀ g = v g := fun g => by
    show Function.update (fun w => Q w g) s₀ (v g) s₀ = v g
    exact Function.update_self _ _ _
  have hFd : ∀ g, DifferentiableOn ℂ (F · g) (Metric.ball s₀ r₁) := by
    intro g
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds s₀ hr₁)).1 ⟨?_, ?_⟩
    · intro z hz
      have hne : z ≠ s₀ := fun e => hz.2 (Set.mem_singleton_iff.2 e)
      refine ((hQd g z hz.1 hne).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact hFQ g w hw
    · show ContinuousAt (Function.update (fun w => Q w g) s₀ (v g)) s₀
      exact continuousAt_update_same.2 (htend g)
  have hHol : ∀ g, ∀ z ∈ Metric.ball s₀ r₁, HolValueAt (h · g) z (F z g) := by
    intro g z hz
    by_cases hne : z = s₀
    · subst hne; rw [hFs]; exact hv g
    · rw [hFQ g z hne]
      exact (hext g z (hbU z hz)).holValueAt_iff.2
        ((hQd g z hz hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

  set ρ : ℝ := 3 * r₁ / 4 with hρ
  have hρ0 : ρ ≠ 0 := by rw [hρ]; positivity
  set K : ℂ × G → ℝ → ℂ := fun y θ => (circleMap 0 ρ θ * Complex.I) •
    ((circleMap s₀ ρ θ - y.1)⁻¹ • (Ê (circleMap s₀ ρ θ) y.2 / p.eval (circleMap s₀ ρ θ))) with hK
  have hcirc : ∀ θ, circleMap s₀ ρ θ ∈ Metric.ball s₀ r₁ := fun θ => by
    rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by rw [hρ]; positivity)]
    rw [hρ]; linarith
  have hrep : ∀ y ∈ Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G),
      F y.1 y.2 = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, K y θ := by
    rintro ⟨z, g⟩ ⟨hz, -⟩
    have hzρ : z ∈ Metric.ball s₀ ρ := Metric.ball_subset_ball (by rw [hρ]; linarith) hz
    have hcl : Metric.closedBall s₀ ρ ⊆ Metric.ball s₀ r₁ := Metric.closedBall_subset_ball (by rw [hρ]; linarith)
    rw [← Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) Set.countable_empty hzρ ((hFd g).continuousOn.mono hcl)
      (fun x hx => (hFd g).differentiableAt (Metric.isOpen_ball.mem_nhds (hcl (Metric.ball_subset_closedBall hx.1))))]
    congr 1
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hK, deriv_circleMap]
    rw [hFQ g _ (circleMap_ne_center hρ0)]
  have hcont : ContinuousOn (fun y : ℂ × G => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, K y θ)
      (Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) := by
    rw [continuousOn_iff_continuous_restrict]
    show Continuous fun x : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) =>
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, K x.1 θ
    suffices hI : Continuous fun x : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) =>
        ∫ θ in (0 : ℝ)..2 * Real.pi, K x.1 θ from
      (continuous_const : Continuous fun _ : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) =>
        (2 * Real.pi * Complex.I : ℂ)⁻¹).smul hI
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G))) θ => K x.1 θ) ?_ 0 (2 * Real.pi)
    show Continuous fun q : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) × ℝ => (circleMap 0 ρ q.2 * Complex.I) •
      ((circleMap s₀ ρ q.2 - q.1.1.1)⁻¹ • (Ê (circleMap s₀ ρ q.2) q.1.1.2 / p.eval (circleMap s₀ ρ q.2)))
    have hc1 : Continuous fun q : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) × ℝ => circleMap s₀ ρ q.2 :=
      (continuous_circleMap s₀ ρ).comp continuous_snd
    have hE : Continuous fun q : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) × ℝ =>
        Ê (circleMap s₀ ρ q.2) q.1.1.2 :=
      hc.comp_continuous (f := fun q : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) × ℝ =>
        (circleMap s₀ ρ q.2, q.1.1.2)) (hc1.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
        (fun q => ⟨hbU _ (hcirc q.2), Set.mem_univ _⟩)
    have hP : Continuous fun q : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) × ℝ => p.eval (circleMap s₀ ρ q.2) :=
      p.continuous.comp hc1
    have hz : Continuous fun q : ↥(Metric.ball s₀ (r₁ / 2) ×ˢ (Set.univ : Set G)) × ℝ => q.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    refine ((continuous_circleMap 0 ρ).comp continuous_snd |>.mul continuous_const).smul ?_
    refine ((hc1.sub hz).inv₀ fun q => ?_).smul (hE.div hP fun q => ?_)
    · have hq : q.1.1.1 ∈ Metric.ball s₀ ρ := Metric.ball_subset_ball (by rw [hρ]; linarith) q.1.2.1
      exact sub_ne_zero.2 (circleMap_ne_mem_ball hq q.2)
    · exact hbp _ (hcirc q.2) (circleMap_ne_center hρ0)
  refine ⟨r₁ / 2, F, by positivity, hcont.congr hrep, fun g => (hFd g).mono (Metric.ball_subset_ball (by linarith)),
    hFs, fun g z hz => hHol g z (Metric.ball_subset_ball (by linarith) hz)⟩
end PositivityTheory.SiegelWeilFormula.Atop
