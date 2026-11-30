-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.HP.hasDerivAt_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:51.035027+00:00
-- url     : https://prove2.me/submissions/23e19b73-1e01-45bf-a1f0-d5dfb2b9cd47

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Theorems.hex_f4.hex_f6.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_continuousOn_deriv
import Theorems.hex_d7.hex_21.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_aesm_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.HP
variable {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace PositivityTheory.Rg.Sw.AbsSt.HP
theorem _root_.solution {μ : Measure X} [IsFiniteMeasure μ] {C : Set X} (hC : IsCompact C) (hCn : μ Cᶜ = 0)
    {U : Set ℂ} {F : X → ℂ → ℂ} (hU : IsOpen U)
    (hF : ContinuousOn (fun y : X × ℂ => F y.1 y.2) (C ×ˢ U)) (hd : ∀ x ∈ C, DifferentiableOn ℂ (F x) U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : HasDerivAt (fun z => ∫ x, F x z ∂μ) (∫ x, deriv (F x) z₀ ∂μ) z₀ := by
  have hcz : ∀ z ∈ U, ContinuousOn (fun x => F x z) C := fun z hz =>
    hF.comp (by fun_prop : Continuous fun x : X => (x, z)).continuousOn (fun x hx => ⟨hx, hz⟩)
  have hmeas : ∀ z ∈ U, AEStronglyMeasurable (fun x => F x z) μ :=
    fun z hz => aesm_of hC hCn (hcz z hz)
  have hae : ∀ᵐ x ∂μ, x ∈ C := ae_iff.mpr hCn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hsub : closedBall z₀ (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hD := continuousOn_deriv hU hF hd
  obtain ⟨M, hM⟩ := (hC.prod (isCompact_closedBall z₀ (ε / 2))).exists_bound_of_continuousOn
    (hD.mono (prod_mono subset_rfl hsub))
  obtain ⟨M0, hM0⟩ := (hC.prod (isCompact_closedBall z₀ (ε / 2))).exists_bound_of_continuousOn
    (hF.mono (prod_mono subset_rfl hsub))
  have hint : Integrable (fun x => F x z₀) μ := by
    refine Integrable.of_bound (hmeas z₀ hz₀) M0 ?_
    filter_upwards [hae] with x hx
    exact hM0 (x, z₀) ⟨hx, mem_closedBall_self (half_pos hε).le⟩
  have hcd : ContinuousOn (fun x => deriv (F x) z₀) C :=
    hD.comp (by fun_prop : Continuous fun x : X => (x, z₀)).continuousOn (fun x hx => ⟨hx, hz₀⟩)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun z x => F x z)
    (F' := fun z x => deriv (F x) z) (bound := fun _ => M)
    (closedBall_mem_nhds z₀ (half_pos hε))
    (Filter.eventually_of_mem (hU.mem_nhds hz₀) hmeas) hint (aesm_of hC hCn hcd)
    (by filter_upwards [hae] with x hx z hz using hM (x, z) ⟨hx, hz⟩)
    (integrable_const M)
    (by
      filter_upwards [hae] with x hx z hz
      exact (((hd x hx) z (hsub hz)).differentiableAt (hU.mem_nhds (hsub hz))).hasDerivAt)
  exact key.2
end PositivityTheory.Rg.Sw.AbsSt.HP
