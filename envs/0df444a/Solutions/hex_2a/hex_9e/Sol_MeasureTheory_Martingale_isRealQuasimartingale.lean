-- Prove2me | solution 1 for MeasureTheory.Martingale.isRealQuasimartingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:58:33.850237+00:00
-- url     : https://prove2.me/submissions/33a18c92-6c95-45cd-8f41-3085145279c3

import Definitions.hex_ad.hex_57.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F004



set_option autoImplicit false

open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}
variable [TopologicalSpace ι] [OrderBot ι] [OrderTopology ι]
  [DenselyOrdered ι] [NoMaxOrder ι]


theorem _root_.solution
    [SigmaFiniteFiltration μ 𝓕] (hX : Martingale X 𝓕 μ) :
    IsRealQuasimartingale 𝓕 X μ := by
  classical
  refine ⟨hX.stronglyAdapted.adapted, hX.integrable, fun t => ?_⟩
  refine ⟨0, fun S => ?_⟩
  have hincr {s : Set Ω} {a b : ι} (hab : a ≤ b)
      (hs : MeasurableSet[𝓕 a] s) :
      ∫ ω in s, (X (min b t) ω - X (min a t) ω) ∂μ = 0 := by
    rcases le_or_gt a t with hat | hta
    · rw [min_eq_left hat,
        integral_sub (hX.integrable _).integrableOn
          (hX.integrable _).integrableOn,
        ← hX.setIntegral_eq (le_min hab hat) hs, sub_self]
    · simp [min_eq_right (hta.le.trans hab), min_eq_right hta.le]
  have hstop (q : ι) (ω : Ω) :
      stoppedProcess X (fun _ => (t : WithTop ι)) q ω = X (min q t) ω := by
    rcases le_total q t with h | h
    · rw [stoppedProcess_eq_of_le (τ := fun _ => (t : WithTop ι)) (i := q) (ω := ω)
        (WithTop.coe_le_coe.2 h), min_eq_left h]
    · rw [stoppedProcess_eq_of_ge (τ := fun _ => (t : WithTop ι)) (i := q) (ω := ω)
        (WithTop.coe_le_coe.2 h), min_eq_right h]
      rfl
  have hfun : ∀ ω, (S.indicator (1 : ℝ)).integral
      (ContinuousLinearMap.mul ℝ ℝ) X t ω =
      ∑ p ∈ S.I, (S.set p).indicator
        (fun ω => X (min p.2 t) ω - X (min p.1 t) ω) ω := by
    intro ω
    rw [ElementaryPredictableSet.integral_indicator_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ContinuousLinearMap.mul_apply', one_mul,
      hstop]
  have hint : ∀ p ∈ S.I, Integrable
      (fun ω => (S.set p).indicator
        (fun ω => X (min p.2 t) ω - X (min p.1 t) ω) ω) μ :=
    fun p hp => ((hX.integrable _).sub (hX.integrable _)).indicator
      (𝓕.le _ _ (S.measurableSet_set p hp))
  change μ[(S.indicator (1 : ℝ)).integral
    (ContinuousLinearMap.mul ℝ ℝ) X t] ≤ 0
  calc
    μ[(S.indicator (1 : ℝ)).integral
      (ContinuousLinearMap.mul ℝ ℝ) X t]
        = ∫ ω, ∑ p ∈ S.I, (S.set p).indicator
            (fun ω => X (min p.2 t) ω - X (min p.1 t) ω) ω ∂μ :=
      integral_congr_ae (Eventually.of_forall hfun)
    _ = ∑ p ∈ S.I, ∫ ω, (S.set p).indicator
          (fun ω => X (min p.2 t) ω - X (min p.1 t) ω) ω ∂μ :=
      integral_finsetSum _ hint
    _ = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [integral_indicator (𝓕.le _ _ (S.measurableSet_set p hp))]
      exact hincr (S.le_of_mem_I p hp) (S.measurableSet_set p hp)
    _ ≤ 0 := le_rfl

end ProbabilityTheory
