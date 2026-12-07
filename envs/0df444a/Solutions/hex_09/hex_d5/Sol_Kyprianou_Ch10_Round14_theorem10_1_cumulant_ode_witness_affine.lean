-- Prove2me | solution 1 for Kyprianou.Ch10.Round14.theorem10_1_cumulant_ode_witness_affine
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T00:17:09.80653+00:00
-- url     : https://prove2.me/submissions/7e6e5640-145a-45d8-aef1-eb000e88e8ea

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

namespace Kyprianou.Ch10.Round14

/-- `exp x ≤ 1` whenever `x ≤ 0`. -/
theorem exp_le_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 := by
  have h := (Real.exp_le_exp).mpr hx
  simpa using h

/-- `1 ≤ exp x` whenever `0 ≤ x`. -/
theorem one_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.exp x := by
  have h := (Real.exp_le_exp).mpr hx
  simpa using h

/-- The cumulant of a jump-free, variance-free mechanism is affine in the
parameter: `psi s = -(killing) - drift * s`. -/
theorem psi_affine_of (T : Mechanism.Parameters) (hv : T.gaussianVariance = 0)
    (hj : T.jumps = (0 : Measure ℝ≥0)) (s : ℝ) (hs : 0 ≤ s) :
    Mechanism.psi T (Real.toNNReal s) = -(T.killing : ℝ) - T.drift * s := by
  have hco : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs
  simp [Mechanism.psi, hv, hj, Mechanism.jumpIntegrand, hco] <;> ring

/-- The derivative of the affine witness `theta + k t` at zero drift. -/
theorem hasDerivAt_affine_zero (θ k : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => θ + (k : ℝ) * s) (k : ℝ) t := by
  have h1 : HasDerivAt (fun _ : ℝ => θ) 0 t := hasDerivAt_const t _
  have h2 : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) t := by
    have h := (hasDerivAt_id t).const_mul (k : ℝ)
    convert h using 1
    all_goals first | rfl | (funext s; rfl) | ring
  have h := h1.add h2
  convert h using 1
  all_goals first | rfl | (funext s; rfl) | ring

/-- The derivative of the affine witness `(theta + A) * exp (d t) - A` at
nonzero drift. -/
theorem hasDerivAt_affine_nonzero (θ d A : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (θ + A) * Real.exp ((d : ℝ) * s) - A)
      ((d : ℝ) * (θ + A) * Real.exp ((d : ℝ) * t)) t := by
  have hk : HasDerivAt (fun s : ℝ => (d : ℝ) * s) (d : ℝ) t := by
    have h := (hasDerivAt_id t).const_mul (d : ℝ)
    convert h using 1
    all_goals first | rfl | (funext s; rfl) | ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp ((d : ℝ) * s))
      (Real.exp ((d : ℝ) * t) * (d : ℝ)) t := by
    convert hk.exp using 1
    all_goals first | rfl | (funext s; rfl) | ring
  have hmul : HasDerivAt (fun s : ℝ => (θ + A) * Real.exp ((d : ℝ) * s))
      ((θ + A) * (Real.exp ((d : ℝ) * t) * (d : ℝ))) t := by
    convert hexp.const_mul (θ + A) using 1
    all_goals first | rfl | (funext s; rfl) | ring
  have h := hmul.sub (hasDerivAt_const t A)
  convert h using 1
  all_goals first | rfl | (funext s; rfl) | ring

/-- The affine witness is nonnegative at every nonnegative time, also when the
drift is nonzero and the killing rate is positive. -/
theorem affine_witness_nonneg (T : Mechanism.Parameters) (htd : T.drift ≠ 0)
    (θ : ℝ≥0) (t : ℝ) (ht : 0 ≤ t) :
    (0 : ℝ) ≤ ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * t)
      - (T.killing : ℝ) / T.drift := by
  have hθ : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast θ.coe_nonneg
  have hk : (0 : ℝ) ≤ (T.killing : ℝ) := by exact_mod_cast T.killing.coe_nonneg
  have hkey : ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * t)
        - (T.killing : ℝ) / T.drift =
      (θ : ℝ) * Real.exp (T.drift * t)
        + ((T.killing : ℝ) / T.drift) * (Real.exp (T.drift * t) - 1) := by ring
  rw [hkey]
  have hexp : (0 : ℝ) ≤ Real.exp (T.drift * t) := Real.exp_nonneg _
  have hmain : (0 : ℝ) ≤ (θ : ℝ) * Real.exp (T.drift * t) := mul_nonneg hθ hexp
  by_cases hdp : 0 < T.drift
  · have hA : (0 : ℝ) ≤ (T.killing : ℝ) / T.drift :=
      div_nonneg hk (le_of_lt hdp)
    have hdt : (0 : ℝ) ≤ T.drift * t := mul_nonneg (le_of_lt hdp) ht
    have hone : 1 ≤ Real.exp (T.drift * t) := one_le_exp_of_nonneg hdt
    have hsecond : (0 : ℝ) ≤ ((T.killing : ℝ) / T.drift) * (Real.exp (T.drift * t) - 1) :=
      mul_nonneg hA (sub_nonneg.mpr hone)
    exact add_nonneg hmain hsecond
  · have hdl : T.drift < 0 := lt_of_le_of_ne (le_of_not_gt hdp) htd
    have hA : (T.killing : ℝ) / T.drift ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hk (le_of_lt hdl)
    have hdt : T.drift * t ≤ 0 := by
      have h : t * T.drift ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (le_of_lt hdl)
      simpa [mul_comm] using h
    have hone : Real.exp (T.drift * t) ≤ 1 := exp_le_one_of_nonpos hdt
    have hsecond : (0 : ℝ) ≤ ((T.killing : ℝ) / T.drift) * (Real.exp (T.drift * t) - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hA (sub_nonpos.mpr hone)
    exact add_nonneg hmain hsecond

/-- The cumulant ODE witness for the affine class at zero drift: the cumulant
grows linearly at the killing rate. -/
theorem hasCumulantODE_affine_zero (T : Mechanism.Parameters) (htd : T.drift = 0)
    (hv : T.gaussianVariance = 0) (hj : T.jumps = (0 : Measure ℝ≥0)) :
    Mechanism.HasCumulantODE (fun t θ => (θ : ℝ) + (T.killing : ℝ) * t) T := by
  constructor
  · intro θ
    show ((θ : ℝ) + (T.killing : ℝ) * 0) = (θ : ℝ)
    simp
  · intro t ht θ
    constructor
    · have hθ : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast θ.coe_nonneg
      have hk : (0 : ℝ) ≤ (T.killing : ℝ) := by exact_mod_cast T.killing.coe_nonneg
      have hnonneg : (0 : ℝ) ≤ (θ : ℝ) + (T.killing : ℝ) * t := by positivity
      exact hnonneg
    · show HasDerivWithinAt (fun s : ℝ => (θ : ℝ) + (T.killing : ℝ) * s)
          (-(Mechanism.psi T (Real.toNNReal ((θ : ℝ) + (T.killing : ℝ) * t)))) (Ici (0 : ℝ)) t
      have hnonneg : (0 : ℝ) ≤ (θ : ℝ) + (T.killing : ℝ) * t := by positivity
      have hpsi : Mechanism.psi T (Real.toNNReal ((θ : ℝ) + (T.killing : ℝ) * t)) =
          -(T.killing : ℝ) - T.drift * ((θ : ℝ) + (T.killing : ℝ) * t) :=
        psi_affine_of T hv hj _ hnonneg
      rw [hpsi]
      have hval : -( -(T.killing : ℝ) - T.drift * ((θ : ℝ) + (T.killing : ℝ) * t)) =
          (T.killing : ℝ) := by
        rw [htd]
        ring
      rw [hval]
      convert (hasDerivAt_affine_zero (θ : ℝ) (T.killing : ℝ) t).hasDerivWithinAt using 1
      all_goals first | rfl | (funext s; rfl) | ring

/-- The cumulant ODE witness for the affine class at nonzero drift: the
cumulant solves the linear ODE `u' = killing + drift * u`. -/
theorem hasCumulantODE_affine_nonzero (T : Mechanism.Parameters) (htd : T.drift ≠ 0)
    (hv : T.gaussianVariance = 0) (hj : T.jumps = (0 : Measure ℝ≥0)) :
    Mechanism.HasCumulantODE
      (fun t θ => ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * t)
        - (T.killing : ℝ) / T.drift) T := by
  constructor
  · intro θ
    show ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * 0)
        - (T.killing : ℝ) / T.drift = (θ : ℝ)
    simp <;> ring
  · intro t ht θ
    constructor
    · exact affine_witness_nonneg T htd θ t ht
    · show HasDerivWithinAt
          (fun s : ℝ => ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * s)
            - (T.killing : ℝ) / T.drift)
          (-(Mechanism.psi T (Real.toNNReal (((θ : ℝ) + (T.killing : ℝ) / T.drift)
            * Real.exp (T.drift * t) - (T.killing : ℝ) / T.drift)))) (Ici (0 : ℝ)) t
      have hnonneg : (0 : ℝ) ≤ ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * t)
          - (T.killing : ℝ) / T.drift := affine_witness_nonneg T htd θ t ht
      have hpsi : Mechanism.psi T (Real.toNNReal (((θ : ℝ) + (T.killing : ℝ) / T.drift)
          * Real.exp (T.drift * t) - (T.killing : ℝ) / T.drift)) =
          -(T.killing : ℝ) - T.drift * (((θ : ℝ) + (T.killing : ℝ) / T.drift)
            * Real.exp (T.drift * t) - (T.killing : ℝ) / T.drift) :=
        psi_affine_of T hv hj _ hnonneg
      rw [hpsi]
      have hval : -( -(T.killing : ℝ) - T.drift * (((θ : ℝ) + (T.killing : ℝ) / T.drift)
            * Real.exp (T.drift * t) - (T.killing : ℝ) / T.drift)) =
          T.drift * ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * t) := by
        field_simp [htd]
        ring
      rw [hval]
      convert (hasDerivAt_affine_nonzero (θ : ℝ) T.drift ((T.killing : ℝ) / T.drift) t).hasDerivWithinAt using 1
      all_goals first | rfl | (funext s; rfl) | ring

end Kyprianou.Ch10.Round14

/-- The cumulant ODE witness exists for every jump-free, variance-free
mechanism: the affine class of killing and drift only.

This is the affine fragment of the Round 8 witness
`Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution`, whose statement
quantifies over all mechanisms, jump diffusions included. -/
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      T.jumps = 0 → T.gaussianVariance = 0 →
      ∃ (u : ℝ → Kyprianou.Ch10.Time → ℝ),
        Kyprianou.Ch10.Mechanism.HasCumulantODE u T := by
  intro T hj hv
  refine ⟨fun t θ => if T.drift = 0 then (θ : ℝ) + (T.killing : ℝ) * t
    else ((θ : ℝ) + (T.killing : ℝ) / T.drift) * Real.exp (T.drift * t)
      - (T.killing : ℝ) / T.drift, ?_⟩
  by_cases htd : T.drift = 0
  · simp only [if_pos htd]
    exact Kyprianou.Ch10.Round14.hasCumulantODE_affine_zero T htd hv hj
  · simp only [if_neg htd]
    exact Kyprianou.Ch10.Round14.hasCumulantODE_affine_nonzero T htd hv hj
