-- Prove2me | solution 1 for GlobalTheory.Chamber.contDiff_intervalIntegral_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:09:58.876729+00:00
-- url     : https://prove2.me/submissions/c957b15a-b3c7-4a3f-9cbf-29fa788c30d8

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplaneFactor
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
namespace GlobalTheory.Chamber
theorem _root_.solution {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ fun p => ∫ t in (0 : ℝ)..1, Φ (p, t) := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) fun _ => (1 : ℂ)
  have hf : Integrable f volume :=
    by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
    first
    | exact integrableOn_const (by simp)
    | exact integrableOn_const.2 (Or.inr (by simp))
    | exact (continuous_const.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  let K : Set ℝ := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, by linarith⟩
  have key := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.mul ℝ ℂ) (s := (Set.univ : Set P)) (v := fun _ => (0 : ℝ)) contDiffOn_const
    (f := f) (μ := volume) (g := fun p z => (χ (-z) : ℂ) * Φ (p, -z))
    (k := Metric.closedBall 0 (R + 1)) isOpen_univ (isCompact_closedBall _ _) ?_ hf.locallyIntegrable ?_
  · rw [contDiffOn_univ] at key
    convert key using 2 with p
    rw [convolution_def, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.mul_apply', zero_sub, neg_neg, f]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · have hxK : x ∈ K := Set.Ioc_subset_Icc_self hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, χ.one_of_mem_closedBall (hR hxK)]; simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  · intro p z _ hz
    have : χ (-z) = 0 := by
      apply χ.zero_of_le_dist
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      simpa [χ] using hz.le
    simp [this]
  · refine ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun q : P × ℝ => ((χ (-q.2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_snd.neg)
    exact h1.mul (hΦ.comp (contDiff_fst.prodMk contDiff_snd.neg))
end GlobalTheory.Chamber
