-- Prove2me | solution 1 for TemporalVoter.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:21:30.523566+00:00
-- url     : https://prove2.me/submissions/2b849b74-79a6-4600-8d04-29376bdbef1b

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Martingale.OptionalStopping

open Filter MeasureTheory
open scoped MeasureTheory ProbabilityTheory

set_option autoImplicit false

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P)
    (hX_nonneg : ∀ n ω, 0 ≤ X n ω) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (t : ℕ) (ht : ∀ᵐ ω ∂P, (t : WithTop ℕ) ≤ τ ω) :
    P[stoppedValue X τ | ℱ t] ≤ᵐ[P] X t := by
  let Y := stoppedProcess X τ
  let Z := stoppedValue X τ
  let A (n : ℕ) : Set Ω := {ω | τ ω ≤ (n : WithTop ℕ)}
  have hY : Supermartingale Y ℱ P := by
    have h := (hX.neg.stoppedProcess hτ).neg
    have hneg : stoppedProcess (-X) τ = -Y := rfl
    simpa only [hneg, neg_neg] using h
  have hYt : Y t =ᵐ[P] X t :=
    ht.mono fun ω hω => stoppedProcess_eq_of_le hω
  have hA : ∀ n, MeasurableSet (A n) :=
    fun n => ℱ.le n _ (hτ n)
  -- The sets on which τ has already occurred cover almost every path.
  have hcover : AECover P atTop A := by
    refine ⟨?_, hA⟩
    filter_upwards [hτ_fin] with ω hω
    lift τ ω to ℕ using hω with k hk
    exact eventually_atTop.2 ⟨k, fun n hn => by
      change τ ω ≤ (n : WithTop ℕ)
      rw [← hk]
      exact WithTop.coe_le_coe.mpr hn⟩
  have hYZ (n : ℕ) : Y n =ᵐ[P.restrict (A n)] Z :=
    (ae_restrict_iff' (hA n)).2 (ae_of_all _ fun _ hω => stoppedProcess_eq_of_ge hω)
  have hZlocal (n : ℕ) : IntegrableOn Z (A n) P :=
    (hY.integrable n).integrableOn.congr (hYZ n)
  have hZnonneg : 0 ≤ᵐ[P] Z :=
    ae_of_all _ fun ω => hX_nonneg _ ω
  -- On A n, the stopped process at time n agrees with the stopped value.
  have hset (s : Set Ω) (hs : MeasurableSet[ℱ t] s) (n : ℕ) (hn : t ≤ n) :
      ∫ ω in A n, Z ω ∂(P.restrict s) ≤ ∫ ω in s, X t ω ∂P := by
    rw [Measure.restrict_restrict (hA n)]
    have hsub : P.restrict (A n ∩ s) ≤ P.restrict (A n) :=
      Measure.restrict_mono Set.inter_subset_left le_rfl
    rw [← integral_congr_ae (ae_mono hsub (hYZ n))]
    calc
      (∫ ω in A n ∩ s, Y n ω ∂P) ≤ ∫ ω in s, Y n ω ∂P :=
        setIntegral_mono_set (hY.integrable n).integrableOn
          (ae_of_all _ fun ω => hX_nonneg _ ω) (ae_of_all _ Set.inter_subset_right)
      _ ≤ ∫ ω in s, Y t ω ∂P := hY.setIntegral_le hn hs
      _ = ∫ ω in s, X t ω ∂P := integral_congr_ae (ae_restrict_of_ae hYt)
  -- The bound on the exhaustion gives integrability before we pass to the limit.
  have hZint : Integrable Z P := by
    apply hcover.integrable_of_integral_bounded_of_nonneg_ae (∫ ω, X t ω ∂P) hZlocal hZnonneg
    refine eventually_atTop.2 ⟨t, fun n hn => ?_⟩
    simpa only [Measure.restrict_univ] using hset Set.univ MeasurableSet.univ n hn
  have hZset (s : Set Ω) (hs : MeasurableSet[ℱ t] s) :
      ∫ ω in s, Z ω ∂P ≤ ∫ ω in s, X t ω ∂P := by
    apply le_of_tendsto (hcover.restrict.integral_tendsto_of_countably_generated hZint.integrableOn)
    exact eventually_atTop.2 ⟨t, fun n hn => hset s hs n hn⟩
  -- Work on the smaller σ-algebra to turn setwise bounds into an a.e. inequality.
  have hcond : StronglyMeasurable[ℱ t] (P[Z | ℱ t]) := stronglyMeasurable_condExp
  have hXt : StronglyMeasurable[ℱ t] (X t) := hX.stronglyAdapted t
  apply ae_le_of_ae_le_trim (hm := ℱ.le t)
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim (ℱ.le t) hcond)
    ((hX.integrable t).trim (ℱ.le t) hXt) (fun s hs _ => ?_)
  rw [← setIntegral_trim (ℱ.le t) hcond hs, ← setIntegral_trim (ℱ.le t) hXt hs,
    setIntegral_condExp (ℱ.le t) hZint hs]
  exact hZset s hs
