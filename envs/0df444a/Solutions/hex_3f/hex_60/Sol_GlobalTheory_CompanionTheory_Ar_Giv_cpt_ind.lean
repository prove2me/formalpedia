-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:11:50.857777+00:00
-- url     : https://prove2.me/submissions/a58a0c4c-a76f-465c-8c20-7dac36b6770a

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_68.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_maMeasure
import Theorems.hex_58.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_meas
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (hne : Nonempty (ChartPartition A)) (Φ : Fin e → LocPot X) {K U S : Set X} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    (hS : MeasurableSet S) (hSK : S ⊆ K) {f : X → ℝ} (hf : ContinuousOn f U) :
    Integrable (S.indicator f) (maMeasure A Φ) ∧ ∫ x in S, f x ∂maMeasure A Φ =
      ∑ j, ∫ y in cptSet A hne.some K j,
        S.indicator f ((A.chart j).symm y) * max (cptW A hne.some Φ j y) 0 := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.mono hKU)
  have hb : ∀ x ∈ K, |S.indicator f x| ≤ M := fun x hx => by
    by_cases hxS : x ∈ S
    · simpa [Set.indicator_of_mem hxS, Real.norm_eq_abs] using hM x hx
    · rw [Set.indicator_of_notMem hxS, abs_zero]
      exact (norm_nonneg _).trans (hM x hx)
  have key := cpt_maMeasure A hne Φ hK.isClosed hKU hc (cpt_meas hU hS (hSK.trans hKU) hf)
    (fun x hx => Set.indicator_of_notMem (fun h => hx (hSK h)) _) hb
  refine ⟨key.1, ?_⟩
  rw [← integral_indicator hS]
  exact key.2
end GlobalTheory.CompanionTheory.Ar.Giv
