-- Prove2me | solution 1 for RootFieldNumerics.A1.isPotential_sumPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:39.369803+00:00
-- url     : https://prove2.me/submissions/bd467dae-a75c-49ba-be62-0531643bf050

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace RootFieldNumerics.A1
theorem _root_.solution {A : FinHolAtlas e X} {σ : Type} [Fintype σ] (c : σ → ℝ) {P : σ → LocPot X}
    (hP : ∀ a, IsPotential A (P a)) : IsPotential A (sumPot c P) := by
  refine ⟨fun x j => ?_, fun x x' y hy => ?_⟩
  · have : ContDiffOn ℝ ∞ (fun z => ∑ a, c a * ((P a).φ x ∘ (A.chart j).symm) z)
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (sumPot c P).U x) :=
      ContDiffOn.sum fun a _ => contDiffOn_const.mul
        (((hP a).1 x j).mono fun z hz => ⟨hz.1, Set.mem_iInter.1 hz.2 a⟩)
    exact this
  · have h := fun a => (hP a).2 x x' y ⟨Set.mem_iInter.1 hy.1 a, Set.mem_iInter.1 hy.2 a⟩
    choose W hWo hyW G hG hGe using h
    refine ⟨⋂ a, W a, isOpen_iInter_of_finite hWo, Set.mem_iInter.2 hyW, fun z => ∑ a, (c a : ℂ) * G a z,
      fun j z hz => ?_, fun z hz => ?_⟩
    · have : AnalyticAt ℂ (fun z => ∑ a, (c a : ℂ) * (G a ∘ (A.chart j).symm) z) z :=
        Finset.analyticAt_fun_sum _ fun a _ =>
          analyticAt_const.mul (hG a j z ⟨hz.1, Set.mem_iInter.1 hz.2 a⟩)
      exact this
    · simp only [sumPot, Complex.re_sum, Complex.re_ofReal_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hGe a z ⟨⟨Set.mem_iInter.1 hz.1.1 a, Set.mem_iInter.1 hz.1.2 a⟩, Set.mem_iInter.1 hz.2 a⟩]
      ring
end RootFieldNumerics.A1
