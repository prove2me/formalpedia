-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_isAnalyticSubset_compl_Yo_fb7801aec820
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:32:02.295929+00:00
-- url     : https://prove2.me/submissions/01cbfa2e-8f30-4c93-90c3-a87227c7b24e

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Theorems.hex_08.hex_63.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df
import Theorems.hex_6f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_not_mem_Yo_iff_7caae0417cd3
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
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
    A.IsAnalyticSubset R.Yoᶜ := by
  intro x
  obtain ⟨j, hx, hW⟩ := DivisorNull.exists_chart_mem_alt R x
  refine ⟨(R.ψ j).source ∩ R.ψ j ⁻¹' R.W j, (R.ψ j).isOpen_inter_preimage (R.isOpen_kappaOpenNeighbourhood j), ⟨hx, hW⟩,
    1, fun _ y => ∏ i ∈ R.S j, R.ψ j y i, ?_, ?_⟩
  · intro _ k
    have hk := (R.compat j k).1
    show AnalyticOnNhd ℂ (fun z => ∏ i ∈ R.S j, (R.ψ j ∘ (A.chart k).symm) z i) _
    refine Finset.analyticOnNhd_fun_prod _ fun i _ z hz => ?_
    have hz' : AnalyticAt ℂ (R.ψ j ∘ (A.chart k).symm) z := hk z ⟨hz.1, hz.2.1⟩
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D => ℂ) i).analyticAt _).comp hz'
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hy, hs, hw⟩
      exact ⟨⟨hs, hw⟩, fun _ => (DivisorNull.not_mem_Yo_iff R j hs hw).1 hy⟩
    · rintro ⟨⟨hs, hw⟩, h⟩
      exact ⟨(DivisorNull.not_mem_Yo_iff R j hs hw).2 (h 0), hs, hw⟩
end DivisorNull
end GroundTheory.Heights₂.Heights.AnalyticLimit
