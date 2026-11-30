-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.maMeasure_congr_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:50.884051+00:00
-- url     : https://prove2.me/submissions/10d168e7-6281-43b7-a745-2d8860df0086

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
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


section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open Filter Topology LeviFormBoundaryTopology
open scoped ContDiff
private lemma maDens_congr_of_hessC_eq {D : ℕ} (F G : Fin D → (Fin D → ℂ) → ℝ) (z : Fin D → ℂ)
    (c : Fin D → ℝ) (h : ∀ k, G k =ᶠ[𝓝 z] fun y => F k y + c k) : maDens G z = maDens F z := by
  have hk : ∀ k, hessC (G k) z = hessC (F k) z := by
    intro k
    have h2 : fderiv ℝ (G k) =ᶠ[𝓝 z] fderiv ℝ (F k) := by
      filter_upwards [(h k).eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq, fderiv_add_const]
    unfold hessC
    rw [h2.fderiv_eq]
  unfold maDens
  simp only [hk]
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open Filter Topology LeviFormBoundaryTopology
open scoped ContDiff
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : MaMeasureCongrOpenStatement := by
  intro e X _ _ _ A Θ u v V hV hc
  choose c hc using hc
  have hloc : ∀ j, ∀ z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' V,
      locDens A (fun i => Θ i + LocPot.ofFun (u i)) j z =
        locDens A (fun i => Θ i + LocPot.ofFun (v i)) j z := by
    intro j z hz
    have hW : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' V) :=
      (A.chart j).isOpen_inter_preimage_symm hV
    unfold locDens
    symm
    apply maDens_congr_of_hessC_eq _ _ z c
    intro k
    filter_upwards [hW.mem_nhds hz] with y hy
    show (Θ k).φ _ _ + v k _ = (Θ k).φ _ _ + u k _ + c k
    rw [hc k _ hy.2]
    ring
  unfold maMeasure
  split_ifs with h
  · ext t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    simp only [Measure.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hT : MeasurableSet (A.chart j).target := (A.chart j).open_target.measurableSet
    have hW : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' V) :=
      (A.chart j).isOpen_inter_preimage_symm hV
    have hae : ∀ f : (Fin e → ℂ) → ENNReal,
        AEMeasurable (A.chart j).symm ((volume.restrict (A.chart j).target).withDensity f) :=
      fun f => ((A.chart j).continuousOn_symm.aemeasurable hT).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [Measure.map_apply_of_aemeasurable (hae _) (ht.inter hV.measurableSet),
      Measure.map_apply_of_aemeasurable (hae _) (ht.inter hV.measurableSet),
      withDensity_apply', withDensity_apply']
    apply lintegral_congr_ae
    have hsub : (A.chart j).symm ⁻¹' (t ∩ V) ⊆
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' V) ∪ (A.chart j).targetᶜ := by
      intro a ha
      by_cases haT : a ∈ (A.chart j).target
      · exact Or.inl ⟨haT, ha.2⟩
      · exact Or.inr haT
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem hT),
      ae_restrict_mem (hW.measurableSet.union hT.compl)] with a haT haW
    rcases haW with haW | haT'
    · rw [hloc j a haW]
    · exact absurd haT haT'
  · rfl
end ReciprocityTheory.AnForm.P
