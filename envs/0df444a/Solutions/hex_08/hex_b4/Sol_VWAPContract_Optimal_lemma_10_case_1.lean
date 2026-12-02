-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_10_case_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:28.41424+00:00
-- url     : https://prove2.me/submissions/6cb81be9-7d8e-42e4-8625-f5dd4178b093

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open MeasureTheory VWAPContract.Optimal

theorem solution {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) [IsProbabilityMeasure M.P]
    (heta : Measurable M.eta)
    (heps : ∀ t, Integrable (fun ω => M.eps ω t) M.P)
    (hcond : ∀ t, M.P[fun ω => M.eps ω t | etaAlg M] =ᵐ[M.P] fun _ => M.mu)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (hXm : Measurable X)
    (hsum : ∀ᵐ ω ∂M.P, ∑ t, X (M.eta ω) t = 1)
    (hint : ∀ t, Integrable (fun ω => M.eps ω t * X (M.eta ω) t) M.P) :
    (fun ω => ∑ t, M.P[fun ω' => M.eps ω' t * X (M.eta ω') t | etaAlg M] ω)
      =ᵐ[M.P] fun _ => M.mu := by
  have hterm : ∀ t, (M.P[fun ω => M.eps ω t * X (M.eta ω) t | etaAlg M])
      =ᵐ[M.P] fun ω => M.mu * X (M.eta ω) t := by
    intro t
    have hmeas : StronglyMeasurable[etaAlg M] (fun ω => X (M.eta ω) t) :=
      (((measurable_pi_apply t).comp hXm).comp (comap_measurable M.eta)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_right (μ := M.P)
      hmeas (hint t) (heps t)
    filter_upwards [hpull, hcond t] with ω hω hcω
    simpa only [Pi.mul_def, Pi.mul_apply, hcω] using hω
  have hall : ∀ᵐ ω ∂M.P, ∀ t,
      M.P[fun ω' => M.eps ω' t * X (M.eta ω') t | etaAlg M] ω =
        M.mu * X (M.eta ω) t := ae_all_iff.mpr hterm
  filter_upwards [hall, hsum] with ω ht hs
  simp_rw [ht]
  rw [← Finset.mul_sum, hs, mul_one]
