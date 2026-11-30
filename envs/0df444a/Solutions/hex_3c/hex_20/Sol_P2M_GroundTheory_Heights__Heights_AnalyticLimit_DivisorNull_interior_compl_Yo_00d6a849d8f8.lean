-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_interior_compl_Yo_00d6a849d8f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:31:57.711549+00:00
-- url     : https://prove2.me/submissions/18adf8e0-9816-432d-8a79-400ee3b1b426

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Theorems.hex_08.hex_63.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df
import Theorems.hex_6f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace DivisorNull
theorem _root_.solution {A : FinHolAtlas D X} (R : RegChartData A) :
    interior R.Yoᶜ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨U, hUY, hU, hxU⟩ := mem_interior.1 hx
  obtain ⟨j, hxs, hW⟩ := DivisorNull.exists_chart_mem_alt R x
  have hO : IsOpen (R.W j ∩ (R.ψ j).symm ⁻¹' U) := by
    have h2 := ((R.ψ j).isOpen_inter_preimage_symm hU).inter (R.isOpen_kappaOpenNeighbourhood j)
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      exact ⟨⟨R.W_subset j hz, hzU⟩, hz⟩
    · rintro ⟨⟨_, hzU⟩, hz⟩
      exact ⟨hz, hzU⟩
  have hxO : R.ψ j x ∈ R.W j ∩ (R.ψ j).symm ⁻¹' U := by
    refine ⟨hW, ?_⟩
    show (R.ψ j).symm (R.ψ j x) ∈ U
    rw [(R.ψ j).left_inv hxs]
    exact hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hxO
  let w : Fin D → ℂ := fun i => if R.ψ j x i = 0 then ((ε / 2 : ℝ) : ℂ) else R.ψ j x i
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i
    by_cases h : R.ψ j x i = 0
    · simp only [w, if_pos h, ne_eq, Complex.ofReal_eq_zero]
      linarith
    · simp only [w, if_neg h]
      exact h
  have hwb : w ∈ ball (R.ψ j x) ε := by
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    by_cases h : R.ψ j x i = 0
    · rw [Pi.sub_apply]
      simp only [w]
      rw [if_pos h, h, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · simp only [w, Pi.sub_apply, if_neg h, sub_self, norm_zero]
      exact hε
  obtain ⟨hwW, hwU⟩ := hball hwb
  have hsrc : (R.ψ j).symm w ∈ (R.ψ j).source := (R.ψ j).map_target (R.W_subset j hwW)
  have hright : R.ψ j ((R.ψ j).symm w) = w := (R.ψ j).right_inv (R.W_subset j hwW)
  have hprod := (DivisorNull.not_mem_Yo_iff R j hsrc (by rw [hright]; exact hwW)).1 (hUY hwU)
  rw [hright, Finset.prod_eq_zero_iff] at hprod
  obtain ⟨i, -, hi⟩ := hprod
  exact hw0 i hi
end DivisorNull
end GroundTheory.Heights₂.Heights.AnalyticLimit
