-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_iv
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T21:39:32.766966+00:00
-- url     : https://prove2.me/submissions/73b9e9a1-254b-4eb1-9b6f-ef41c932db60

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_ba.hex_bf.Thm_Kyprianou_Ch10_Draft_exercise_10_3_i
import Theorems.hex_22.hex_31.Thm_Kyprianou_Ch10_Grey_subcritical_tilted_laplace_limit
import Theorems.hex_1c.hex_ca.Thm_Kyprianou_Ch10_Grey_subcritical_cumulant_approaches_zero
import Theorems.hex_37.hex_af.Thm_Kyprianou_Ch10_Grey_subcritical_flow_reciprocal_gap
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_81.hex_ec.Thm_Kyprianou_Ch10_Grey_laplace_vanishes_implies_escape
import Theorems.hex_f3.hex_05.Thm_Kyprianou_Ch10_Grey_population_laplace_weak_convergence
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_f5.hex_9f.Thm_Kyprianou_Ch10_Grey_local_subcritical_reciprocal_integrability
import Theorems.hex_f2.hex_ef.Thm_Kyprianou_Ch10_Grey_local_integral_finite_all_positive_endpoints
import Theorems.hex_39.hex_99.Thm_Kyprianou_Ch10_Grey_branching_remainder_tonelli
import Theorems.hex_6b.hex_0e.Thm_Kyprianou_Ch10_Grey_log_moment_kernel_scaling
import Theorems.hex_d2.hex_a2.Thm_Kyprianou_Ch10_Grey_log_moment_inner_kernel_bounds
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)
open Kyprianou.Ch10.StageDExercises (FiniteXLogX)

/-- `psi T 0 = 0` when there is no killing. -/
private theorem psi_zero_of_no_killing (T : Mechanism.Parameters) (hk : T.killing = 0) :
    Mechanism.psi T 0 = 0 := by
  have hInt : (∫ z : Time, Mechanism.jumpIntegrand 0 z ∂ T.jumps) = 0 := by
    have : (∫ z : Time, Mechanism.jumpIntegrand 0 z ∂ T.jumps)
        = ∫ _z : Time, (0 : ℝ) ∂ T.jumps := by
      apply integral_congr_ae
      refine ae_of_all _ (fun z => ?_)
      simp [Mechanism.jumpIntegrand]
    rw [this]
    simp
  simp [Mechanism.psi, hk, hInt]

/-- The tilted law of a population conditioning is a probability law:
its total mass is the first-moment identity at any positive time. -/
private theorem tilted_probability {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hn : 0 ≤ rho)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y rho x C) :
    Conditioning.HasConditionedProbability C := by
  obtain ⟨hInt, hMean⟩ :=
    Kyprianou.Ch10.Grey.actual_population_first_moment Y T hT hk rho hρ hn x 1 hx
  have h1 : C.tilted Set.univ
      = ∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x := by
    have h := hC.2.2 1 Set.univ one_pos MeasurableSet.univ
    rwa [setLIntegral_univ] at h
  show C.tilted Set.univ = 1
  rw [h1]
  have hf_int : Integrable (fun ω => Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ))
      (Y.law x) := by
    have := hInt.const_mul (Real.exp (rho * (1 : ℝ)))
    exact this.div_const _
  have hf_nn : (0 : Ω → ℝ) ≤ᵐ[Y.law x]
      (fun ω => Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ)) := by
    refine ae_of_all _ (fun ω => ?_)
    show (0 : ℝ) ≤ Real.exp (rho * 1) * ENNReal.toReal (Y.process 1 ω) / (x : ℝ)
    exact div_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg) x.coe_nonneg
  have h2 : (∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x)
      = ENNReal.ofReal (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ)
          ∂ Y.law x) := by
    show (∫⁻ ω, ENNReal.ofReal (Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ))
        ∂ Y.law x)
      = ENNReal.ofReal (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ)
          ∂ Y.law x)
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  rw [h2]
  have h3 : (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ) ∂ Y.law x) = 1 := by
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have h1t : ((1 : Time) : ℝ) = 1 := NNReal.coe_one
    rw [integral_div, integral_const_mul, hMean, h1t,
      div_eq_iff (ne_of_gt hxR)]
    have hexp : Real.exp (rho * 1) * Real.exp (-rho * 1) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (rho * 1) * ((x : ℝ) * Real.exp (-rho * 1))
        = (x : ℝ) * (Real.exp (rho * 1) * Real.exp (-rho * 1)) := by ring
      _ = 1 * (x : ℝ) := by rw [hexp]; ring
  rw [h3]
  simp

/-- The real-variable form of the mechanism. -/
private noncomputable abbrev psiR (T : Mechanism.Parameters) : ℝ → ℝ :=
  fun s => Mechanism.psi T (Real.toNNReal s)

private theorem psiR_continuous (T : Mechanism.Parameters) :
    Continuous (psiR T) :=
  (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal

private theorem psiR_ge (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) (θ : Time) (hθ : 0 < θ) :
    ∀ s : ℝ, 0 ≤ s → rho * s ≤ psiR T s :=
  (Kyprianou.Ch10.Grey.subcritical_cumulant_approaches_zero T u hu hk rho hρ hρpos θ hθ).1

private theorem psiR_pos (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) (θ : Time) (hθ : 0 < θ) :
    ∀ s : ℝ, 0 < s → 0 < psiR T s := by
  intro s hs
  have h := psiR_ge T hk rho hρ hρpos u hu θ hθ s hs.le
  exact lt_of_lt_of_le (mul_pos hρpos hs) h

/-- The kernel `H` of the log-moment bounds: `H w = ∫ x in Ioc 0 w, (e^{-x} - 1 + x)/x^2`. -/
private noncomputable def HH (w : ℝ) : ℝ :=
  ∫ x in Set.Ioc (0 : ℝ) w, (Real.exp (-x) - 1 + x) / x ^ 2 ∂volume

private theorem HH_nonneg (w : ℝ) (hw : 0 ≤ w) : 0 ≤ HH w :=
  (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds w hw).1

private theorem HH_le (w : ℝ) (hw : 0 ≤ w) : HH w ≤ w / 2 :=
  (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds w hw).2.1

private theorem HH_lintegral (w : ℝ) (hw : 0 ≤ w) :
    (∫⁻ x in Set.Ioc (0 : ℝ) w, ENNReal.ofReal ((Real.exp (-x) - 1 + x) / x ^ 2) ∂volume)
      = ENNReal.ofReal (HH w) :=
  (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds w hw).2.2.1

private theorem HH_bounds_of_ge_two (w : ℝ) (hw : 2 ≤ w) :
    (1 / 2 : ℝ) * Real.log (w / 2) ≤ HH w ∧ HH w ≤ 1 + Real.log (w / 2) :=
  (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds w (le_trans (by norm_num) hw)).2.2.2 hw

/-- The Tonelli evaluation of the `(psi - rho s)/s^2` lintegral:
the jump part is the lintegral of `z * HH (theta * z)`. -/
private theorem tonelli_eval (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (hM : FiniteLargeJumpFirstMoment T) (θ : Time) :
    (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal ((Mechanism.psi T s.toNNReal - rho * s) / s ^ 2) ∂volume)
      = ENNReal.ofReal ((T.gaussianVariance : ℝ) * (θ : ℝ) / 2)
        + ∫⁻ z : Time, ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) ∂ T.jumps := by
  rw [Kyprianou.Ch10.Grey.branching_remainder_tonelli T hk hM rho hρ θ]
  congr 1
  apply lintegral_congr_ae
  refine ae_of_all _ (fun z => ?_)
  show (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal ((Real.exp (-(s * (z : ℝ))) - 1 + s * (z : ℝ)) / s ^ 2) ∂volume)
      = ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ)))
  rw [Kyprianou.Ch10.Grey.log_moment_kernel_scaling (θ : ℝ) (z : ℝ) z.coe_nonneg]
  rw [HH_lintegral ((θ : ℝ) * (z : ℝ)) (mul_nonneg θ.coe_nonneg z.coe_nonneg)]
  rw [ENNReal.ofReal_mul z.coe_nonneg]

/-- Comparison bounds for `HH` above the threshold `A = max 1 (2/theta)`. -/
private theorem log_split (θ : Time) (hθ : 0 < θ) (z : Time) (hz : (0 : ℝ) < (z : ℝ)) :
    Real.log ((θ : ℝ) * (z : ℝ) / 2) = Real.log (z : ℝ) + Real.log ((θ : ℝ) / 2) := by
  have h1 : (θ : ℝ) * (z : ℝ) / 2 = (z : ℝ) * ((θ : ℝ) / 2) := by ring
  rw [h1, Real.log_mul hz.ne' (by positivity : (0 : ℝ) < (θ : ℝ) / 2).ne']

private theorem log_le_two_HH (θ : Time) (hθ : 0 < θ) (A : Time)
    (hA : ∀ z : Time, A ≤ z → (2 : ℝ) ≤ (θ : ℝ) * (z : ℝ)) (z : Time) (hz : A ≤ z)
    (hzpos : (0 : ℝ) < (z : ℝ)) :
    Real.log (z : ℝ) ≤ 2 * HH ((θ : ℝ) * (z : ℝ)) + |Real.log ((θ : ℝ) / 2)| := by
  obtain ⟨hlow, _⟩ := HH_bounds_of_ge_two ((θ : ℝ) * (z : ℝ)) (hA z hz)
  rw [log_split θ hθ z hzpos] at hlow
  have h := neg_abs_le (Real.log ((θ : ℝ) / 2))
  linarith

private theorem HH_le_of_ge (θ : Time) (hθ : 0 < θ) (A : Time)
    (hA : ∀ z : Time, A ≤ z → (2 : ℝ) ≤ (θ : ℝ) * (z : ℝ)) (z : Time) (hz : A ≤ z)
    (hzpos : (0 : ℝ) < (z : ℝ)) :
    HH ((θ : ℝ) * (z : ℝ)) ≤ 1 + Real.log (z : ℝ) + |Real.log ((θ : ℝ) / 2)| := by
  obtain ⟨_, hup⟩ := HH_bounds_of_ge_two ((θ : ℝ) * (z : ℝ)) (hA z hz)
  rw [log_split θ hθ z hzpos] at hup
  have h := le_abs_self (Real.log ((θ : ℝ) / 2))
  linarith

/-- The jump integrand `z ↦ ofReal (z * HH (theta * z))` is measurable:
it agrees pointwise with a Tonelli lintegral of a jointly measurable kernel. -/
private theorem jump_integrand_measurable (θ : Time) :
    Measurable (fun z : Time => ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ)))) := by
  have hker : Measurable (Function.uncurry (fun (s : ℝ) (z : Time) =>
      ENNReal.ofReal ((Real.exp (-(s * (z : ℝ))) - 1 + s * (z : ℝ)) / s ^ 2))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div
    · apply Measurable.add
      · apply Measurable.sub
        · exact Real.measurable_exp.comp
            ((measurable_fst.mul (measurable_coe_nnreal_real.comp measurable_snd)).neg)
        · exact measurable_const
      · exact measurable_fst.mul (measurable_coe_nnreal_real.comp measurable_snd)
    · exact measurable_fst.pow_const 2
  have h := hker.lintegral_prod_left (μ := volume.restrict (Set.Ioc (0 : ℝ) (θ : ℝ)))
  have heq : (fun z : Time => ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal ((Real.exp (-(s * (z : ℝ))) - 1 + s * (z : ℝ)) / s ^ 2) ∂volume)
      = fun z : Time => ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) := by
    funext z
    show (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal ((Real.exp (-(s * (z : ℝ))) - 1 + s * (z : ℝ)) / s ^ 2) ∂volume)
        = ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ)))
    rw [Kyprianou.Ch10.Grey.log_moment_kernel_scaling (θ : ℝ) (z : ℝ) z.coe_nonneg,
      HH_lintegral ((θ : ℝ) * (z : ℝ)) (mul_nonneg θ.coe_nonneg z.coe_nonneg),
      ENNReal.ofReal_mul z.coe_nonneg]
  rw [heq] at h
  exact h

/-- Step A of the bridge: the reciprocal-gap lintegral and the
`(psi - rho s)/s^2` lintegral are finite at one positive endpoint iff at every one. -/
private theorem bridge_stepA (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) (θ : Time) (hθ : 0 < θ) :
    ((∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ⊤)
      ↔ ((∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal ((psiR T s - rho * s) / s ^ 2) ∂volume) < ⊤) := by
  have hψ1 : ∀ s : ℝ, 0 ≤ s → rho * s ≤ psiR T s :=
    psiR_ge T hk rho hρ hρpos u hu 1 one_pos
  have hψpos : ∀ s : ℝ, 0 < s → 0 < psiR T s :=
    psiR_pos T hk rho hρ hρpos u hu 1 one_pos
  have hCI : ContinuousOn (fun s => 1 / (rho * s) - 1 / psiR T s) (Set.Ioi (0 : ℝ)) := by
    have hψc : ContinuousOn (psiR T) (Set.Ioi (0 : ℝ)) := (psiR_continuous T).continuousOn
    have h1 : ContinuousOn (fun s => 1 / (rho * s)) (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun s hs => mul_ne_zero (ne_of_gt hρpos) (ne_of_gt hs))
    have h2 : ContinuousOn (fun s => 1 / psiR T s) (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.div hψc (fun s hs => (hψpos s hs).ne')
    exact h1.sub h2
  have hNI : ∀ s : ℝ, 0 < s → 0 ≤ 1 / (rho * s) - 1 / psiR T s := by
    intro s hs
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hρpos hs) (hψ1 s hs.le))
  have hCK : ContinuousOn (fun s => (psiR T s - rho * s) / s ^ 2) (Set.Ioi (0 : ℝ)) := by
    have hψc : ContinuousOn (psiR T) (Set.Ioi (0 : ℝ)) := (psiR_continuous T).continuousOn
    exact (hψc.sub (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_id.pow 2) (fun s hs => pow_ne_zero 2 (ne_of_gt hs))
  have hNK : ∀ s : ℝ, 0 < s → 0 ≤ (psiR T s - rho * s) / s ^ 2 := by
    intro s hs
    exact div_nonneg (sub_nonneg.mpr (hψ1 s hs.le)) (sq_nonneg s)
  -- Endpoint transfer for both integrands.
  have eI := (Kyprianou.Ch10.Grey.local_integral_finite_all_positive_endpoints
    (fun s => 1 / (rho * s) - 1 / psiR T s) hCI hNI (θ : ℝ) (by exact_mod_cast hθ))
  have eK := (Kyprianou.Ch10.Grey.local_integral_finite_all_positive_endpoints
    (fun s => (psiR T s - rho * s) / s ^ 2) hCK hNK (θ : ℝ) (by exact_mod_cast hθ))
  have eMid := Kyprianou.Ch10.Grey.local_subcritical_reciprocal_integrability
    T hk rho hρ hρpos
  -- Convert the `∃ a : ℝ` forms to the `∃ ε : Time` forms of `eMid`.
  have convI : (∃ a : ℝ, 0 < a ∧ (∫⁻ s in Set.Ioc (0 : ℝ) a,
        ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ⊤)
      ↔ (∃ ε : Time, 0 < ε ∧ (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
          ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ⊤) := by
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨Real.toNNReal a, Real.toNNReal_pos.mpr ha, by
        rw [Real.coe_toNNReal _ ha.le]; exact h⟩
    · rintro ⟨ε, hε, h⟩
      exact ⟨(ε : ℝ), by exact_mod_cast hε, h⟩
  have convK : (∃ a : ℝ, 0 < a ∧ (∫⁻ s in Set.Ioc (0 : ℝ) a,
        ENNReal.ofReal ((psiR T s - rho * s) / s ^ 2) ∂volume) < ⊤)
      ↔ (∃ ε : Time, 0 < ε ∧ (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
          ENNReal.ofReal ((psiR T s - rho * s) / s ^ 2) ∂volume) < ⊤) := by
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨Real.toNNReal a, Real.toNNReal_pos.mpr ha, by
        rw [Real.coe_toNNReal _ ha.le]; exact h⟩
    · rintro ⟨ε, hε, h⟩
      exact ⟨(ε : ℝ), by exact_mod_cast hε, h⟩
  exact eI.trans (convI.trans (eMid.trans (convK.symm.trans eK.symm)))

/-- Step C of the bridge: finiteness of the Tonelli jump lintegral is `FiniteXLogX`. -/
private theorem bridge_stepC (T : Mechanism.Parameters) (θ : Time) (hθ : 0 < θ)
    (hM : FiniteLargeJumpFirstMoment T) :
    ((∫⁻ z : Time, ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) ∂ T.jumps) < ⊤)
      ↔ FiniteXLogX T := by
  set F : Time → Mass := fun z => ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) with hF
  set C₂ : ℝ := |Real.log ((θ : ℝ) / 2)| with hC₂
  set A : Time := max 1 (Real.toNNReal (2 / (θ : ℝ))) with hA
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hA1 : (1 : Time) ≤ A := le_max_left _ _
  have hAℝ : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hA2 : ∀ z : Time, A ≤ z → (2 : ℝ) ≤ (θ : ℝ) * (z : ℝ) := by
    intro z hz
    have h1 : (2 : ℝ) / (θ : ℝ) ≤ (z : ℝ) := by
      have h2 : (2 : ℝ) / (θ : ℝ) ≤ (A : ℝ) := by
        have h3 : ((Real.toNNReal (2 / (θ : ℝ)) : Time) : ℝ) ≤ (A : ℝ) := by
          have hle : (Real.toNNReal (2 / (θ : ℝ)) : Time) ≤ A := le_max_right _ _
          exact_mod_cast hle
        rwa [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / (θ : ℝ))] at h3
      exact le_trans h2 (by exact_mod_cast hz)
    have h3 : (θ : ℝ) * ((2 : ℝ) / (θ : ℝ)) ≤ (θ : ℝ) * (z : ℝ) :=
      mul_le_mul_of_nonneg_left h1 θ.coe_nonneg
    rwa [mul_div_cancel₀ _ (ne_of_gt hθR)] at h3
  have hM' : (∫⁻ z in Set.Ici (1 : Time), (z : Mass) ∂ T.jumps) < ⊤ := hM
  have hJsplit : (∫⁻ z : Time, F z ∂ T.jumps)
      = (∫⁻ z in Set.Iic (1 : Time), F z ∂ T.jumps)
        + (∫⁻ z in Set.Ioi (1 : Time), F z ∂ T.jumps) := by
    have h := lintegral_add_compl (μ := T.jumps) F (A := Set.Iic (1 : Time)) measurableSet_Iic
    rw [Set.compl_Iic] at h
    exact h.symm
  constructor
  · -- The jump lintegral finite implies `FiniteXLogX`.
    intro hX
    have hFI : (∫⁻ z in Set.Ioi (1 : Time), F z ∂ T.jumps) < ⊤ :=
      lt_of_le_of_lt (by rw [hJsplit]; exact le_add_self) hX
    have hbound : ∀ z ∈ Set.Ioi (1 : Time), (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ))
        ≤ 2 * F z + (ENNReal.ofReal (C₂ * (z : ℝ))
          + ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ))) := by
      intro z hz
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
      have hzpos : (0 : ℝ) < (z : ℝ) := lt_trans zero_lt_one hz1
      have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hz1.le
      have hLHS : (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ))
          = ENNReal.ofReal ((z : ℝ) * Real.log (z : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul z.coe_nonneg]
      rw [hLHS]
      by_cases hzA : z ≤ A
      · have hzAℝ : (z : ℝ) ≤ (A : ℝ) := by exact_mod_cast hzA
        have h1 : (z : ℝ) * Real.log (z : ℝ) ≤ (z : ℝ) * Real.log (A : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hzpos hzAℝ) z.coe_nonneg
        exact (ENNReal.ofReal_le_ofReal h1).trans (le_add_self.trans le_add_self)
      · have hzA' : A ≤ z := le_of_not_ge hzA
        have h1 : Real.log (z : ℝ) ≤ 2 * HH ((θ : ℝ) * (z : ℝ)) + C₂ :=
          log_le_two_HH θ hθ A hA2 z hzA' hzpos
        have h2 : (z : ℝ) * Real.log (z : ℝ)
            ≤ 2 * ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) + C₂ * (z : ℝ) := by
          have h3 : (z : ℝ) * Real.log (z : ℝ)
              ≤ (z : ℝ) * (2 * HH ((θ : ℝ) * (z : ℝ)) + C₂) :=
            mul_le_mul_of_nonneg_left h1 z.coe_nonneg
          have h4 : (z : ℝ) * (2 * HH ((θ : ℝ) * (z : ℝ)) + C₂)
              = 2 * ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) + C₂ * (z : ℝ) := by ring
          exact h3.trans_eq h4
        have h3 : ENNReal.ofReal ((z : ℝ) * Real.log (z : ℝ))
            ≤ 2 * F z + ENNReal.ofReal (C₂ * (z : ℝ)) := by
          have hFz : F z = ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) := by rw [hF]
          have h4 : ENNReal.ofReal (2 * ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ))) + C₂ * (z : ℝ))
              = 2 * F z + ENNReal.ofReal (C₂ * (z : ℝ)) := by
            rw [ENNReal.ofReal_add (mul_nonneg (by norm_num)
              (mul_nonneg z.coe_nonneg (HH_nonneg _ (mul_nonneg θ.coe_nonneg z.coe_nonneg))))
              (mul_nonneg (abs_nonneg _) z.coe_nonneg), hFz,
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_mul z.coe_nonneg, ENNReal.ofReal_mul (abs_nonneg _)]
            simp
          exact (ENNReal.ofReal_le_ofReal h2).trans_eq h4
        have hle : ENNReal.ofReal (C₂ * (z : ℝ))
            ≤ ENNReal.ofReal (C₂ * (z : ℝ))
              + ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ)) := le_self_add
        have hle2 : 2 * F z + ENNReal.ofReal (C₂ * (z : ℝ))
            ≤ 2 * F z + (ENNReal.ofReal (C₂ * (z : ℝ))
              + ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ))) := by
          rw [add_comm (2 * F z) (ENNReal.ofReal (C₂ * (z : ℝ))),
            add_comm (2 * F z) (ENNReal.ofReal (C₂ * (z : ℝ))
              + ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ)))]
          exact add_le_add_left hle _
        exact h3.trans hle2
    have hG1meas : Measurable (fun z : Time => ENNReal.ofReal (C₂ * (z : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_coe_nnreal_real)
    have hG2meas : Measurable (fun z : Time => ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_coe_nnreal_real.mul measurable_const)
    have hGmeas : Measurable (fun z : Time => ENNReal.ofReal (C₂ * (z : ℝ))
        + ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ))) :=
      hG1meas.add hG2meas
    have hsplit : (∫⁻ z in Set.Ioi (1 : Time),
          (2 * F z + (ENNReal.ofReal (C₂ * (z : ℝ))
            + ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ)))) ∂ T.jumps)
        = (∫⁻ z in Set.Ioi (1 : Time), 2 * F z ∂ T.jumps)
          + ((∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal (C₂ * (z : ℝ)) ∂ T.jumps)
            + (∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ))
                ∂ T.jumps)) := by
      rw [lintegral_add_right _ hGmeas, lintegral_add_left' hG1meas.aemeasurable]
    have hP0 : (∫⁻ z in Set.Ioi (1 : Time), 2 * F z ∂ T.jumps) < ⊤ := by
      have hcong : (∫⁻ z in Set.Ioi (1 : Time), 2 * F z ∂ T.jumps)
          = 2 * ∫⁻ z in Set.Ioi (1 : Time), F z ∂ T.jumps :=
        lintegral_const_mul 2 (jump_integrand_measurable θ)
      exact hcong ▸ ENNReal.mul_lt_top (by norm_num) hFI
    have hI1 : (∫⁻ z in Set.Ioi (1 : Time), (z : Mass) ∂ T.jumps) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set Set.Ioi_subset_Ici_self) hM'
    have hP1 : (∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal (C₂ * (z : ℝ)) ∂ T.jumps) < ⊤ := by
      have hcong : (∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal (C₂ * (z : ℝ)) ∂ T.jumps)
          = ENNReal.ofReal C₂ * ∫⁻ z in Set.Ioi (1 : Time), (z : Mass) ∂ T.jumps := by
        rw [← lintegral_const_mul _ measurable_coe_nnreal_ennreal]
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro z _
        show ENNReal.ofReal (C₂ * (z : ℝ)) = ENNReal.ofReal C₂ * (z : Mass)
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ C₂ from abs_nonneg _),
          ENNReal.ofReal_coe_nnreal]
      exact hcong ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI1
    have hP2 : (∫⁻ z in Set.Ioi (1 : Time),
        ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ)) ∂ T.jumps) < ⊤ := by
      have hcong : (∫⁻ z in Set.Ioi (1 : Time),
          ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ)) ∂ T.jumps)
          = ENNReal.ofReal (Real.log (A : ℝ))
            * ∫⁻ z in Set.Ioi (1 : Time), (z : Mass) ∂ T.jumps := by
        rw [← lintegral_const_mul _ measurable_coe_nnreal_ennreal]
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro z _
        show ENNReal.ofReal ((z : ℝ) * Real.log (A : ℝ))
            = ENNReal.ofReal (Real.log (A : ℝ)) * (z : Mass)
        rw [ENNReal.ofReal_mul z.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact mul_comm _ _
      exact hcong ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI1
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hbound)
      (hsplit ▸ ENNReal.add_lt_top.mpr ⟨hP0, ENNReal.add_lt_top.mpr ⟨hP1, hP2⟩⟩)

  · -- FiniteXLogX implies the jump lintegral is finite.
    intro hJ
    have hX' : (∫⁻ z in Set.Ioi (1 : Time), (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ))
        ∂ T.jumps) < ⊤ := hJ
    rw [hJsplit]
    apply ENNReal.add_lt_top.mpr
    constructor
    · -- Small jumps: `z * HH (theta z) ≤ (theta/2) * z^2`, controlled by the second moment.
      have hbound : ∀ z ∈ Set.Iic (1 : Time),
          F z ≤ ENNReal.ofReal ((θ : ℝ) / 2) * ((z : Mass)) ^ 2 := by
        intro z hz
        have hz1 : (z : ℝ) ≤ 1 := by exact_mod_cast hz
        have h1 : (z : ℝ) * HH ((θ : ℝ) * (z : ℝ)) ≤ ((θ : ℝ) / 2) * (z : ℝ) ^ 2 := by
          have h2 := HH_le ((θ : ℝ) * (z : ℝ)) (mul_nonneg θ.coe_nonneg z.coe_nonneg)
          have h3 : (z : ℝ) * HH ((θ : ℝ) * (z : ℝ)) ≤ (z : ℝ) * (((θ : ℝ) * (z : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left h2 z.coe_nonneg
          have h4 : (z : ℝ) * (((θ : ℝ) * (z : ℝ)) / 2) = ((θ : ℝ) / 2) * (z : ℝ) ^ 2 := by ring
          exact h3.trans_eq h4
        have h5 : ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ)))
            ≤ ENNReal.ofReal (((θ : ℝ) / 2) * (z : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal h1
        have h6 : ENNReal.ofReal (((θ : ℝ) / 2) * (z : ℝ) ^ 2)
            = ENNReal.ofReal ((θ : ℝ) / 2) * ((z : Mass)) ^ 2 := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow z.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
        exact h5.trans_eq h6
      have hle : (∫⁻ z in Set.Iic (1 : Time), F z ∂ T.jumps)
          ≤ ENNReal.ofReal ((θ : ℝ) / 2) * ∫⁻ z in Set.Iic (1 : Time), ((z : Mass)) ^ 2
            ∂ T.jumps :=
        (setLIntegral_mono' measurableSet_Iic hbound).trans_eq
          (lintegral_const_mul _ (measurable_coe_nnreal_ennreal.pow_const 2))
      have hle2 : (∫⁻ z in Set.Iic (1 : Time), ((z : Mass)) ^ 2 ∂ T.jumps)
          ≤ ∫⁻ z : Time, min (1 : Mass) ((z : Mass) ^ 2) ∂ T.jumps := by
        have hcong : (∫⁻ z in Set.Iic (1 : Time), ((z : Mass)) ^ 2 ∂ T.jumps)
            = ∫⁻ z in Set.Iic (1 : Time), min (1 : Mass) ((z : Mass) ^ 2) ∂ T.jumps := by
          apply setLIntegral_congr_fun measurableSet_Iic
          intro z hz
          have hz1 : (z : Mass) ≤ 1 := by exact_mod_cast hz
          exact (min_eq_right (pow_le_one₀ zero_le hz1)).symm
        have hleU : (∫⁻ z in Set.Iic (1 : Time), min (1 : Mass) ((z : Mass) ^ 2) ∂ T.jumps)
            ≤ ∫⁻ z : Time, min (1 : Mass) ((z : Mass) ^ 2) ∂ T.jumps := by
          have hmono : (∫⁻ z in Set.Iic (1 : Time), min (1 : Mass) ((z : Mass) ^ 2) ∂ T.jumps)
              ≤ ∫⁻ z in Set.univ, min (1 : Mass) ((z : Mass) ^ 2) ∂ T.jumps :=
            lintegral_mono_set (Set.subset_univ _)
          rwa [setLIntegral_univ] at hmono
        exact hcong ▸ hleU
      exact lt_of_le_of_lt (hle.trans (mul_le_mul_of_nonneg_left hle2 (by positivity)))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.second_order_integrable)
    · -- Large jumps: unified majorant from the two `HH` regimes.
      have hbound : ∀ z ∈ Set.Ioi (1 : Time), F z
          ≤ ENNReal.ofReal (((θ : ℝ) * (A : ℝ) / 2) * (z : ℝ))
            + (ENNReal.ofReal ((1 + C₂) * (z : ℝ))
              + (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ))) := by
        intro z hz
        have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
        have hzpos : (0 : ℝ) < (z : ℝ) := lt_trans zero_lt_one hz1
        have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hz1.le
        by_cases hzA : z ≤ A
        · have hzAℝ : (z : ℝ) ≤ (A : ℝ) := by exact_mod_cast hzA
          have h1 : (z : ℝ) * HH ((θ : ℝ) * (z : ℝ))
              ≤ (((θ : ℝ) * (A : ℝ) / 2)) * (z : ℝ) := by
            have h2 := HH_le ((θ : ℝ) * (z : ℝ)) (mul_nonneg θ.coe_nonneg z.coe_nonneg)
            have h3 : (z : ℝ) * HH ((θ : ℝ) * (z : ℝ)) ≤ (z : ℝ) * (((θ : ℝ) * (z : ℝ)) / 2) :=
              mul_le_mul_of_nonneg_left h2 z.coe_nonneg
            have h4 : (z : ℝ) * (z : ℝ) ≤ (A : ℝ) * (z : ℝ) :=
              mul_le_mul_of_nonneg_right hzAℝ z.coe_nonneg
            have h5 : (z : ℝ) * (((θ : ℝ) * (z : ℝ)) / 2) = ((θ : ℝ) / 2) * ((z : ℝ) * (z : ℝ)) := by
              ring
            have h6 : ((θ : ℝ) / 2) * ((z : ℝ) * (z : ℝ)) ≤ ((θ : ℝ) / 2) * ((A : ℝ) * (z : ℝ)) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
            have h7 : ((θ : ℝ) / 2) * ((A : ℝ) * (z : ℝ)) = (((θ : ℝ) * (A : ℝ) / 2)) * (z : ℝ) := by
              ring
            exact h3.trans ((h5 ▸ h6).trans_eq h7)
          exact (ENNReal.ofReal_le_ofReal h1).trans le_self_add
        · have hzA' : A ≤ z := le_of_not_ge hzA
          have h1 : HH ((θ : ℝ) * (z : ℝ)) ≤ 1 + Real.log (z : ℝ) + C₂ :=
            HH_le_of_ge θ hθ A hA2 z hzA' hzpos
          have h2 : (z : ℝ) * HH ((θ : ℝ) * (z : ℝ))
              ≤ (1 + C₂) * (z : ℝ) + (z : ℝ) * Real.log (z : ℝ) := by
            have h3 : (z : ℝ) * HH ((θ : ℝ) * (z : ℝ))
                ≤ (z : ℝ) * (1 + Real.log (z : ℝ) + C₂) :=
              mul_le_mul_of_nonneg_left h1 z.coe_nonneg
            have h4 : (z : ℝ) * (1 + Real.log (z : ℝ) + C₂)
                = (1 + C₂) * (z : ℝ) + (z : ℝ) * Real.log (z : ℝ) := by ring
            exact h3.trans_eq h4
          have h3 : ENNReal.ofReal ((z : ℝ) * HH ((θ : ℝ) * (z : ℝ)))
              ≤ ENNReal.ofReal ((1 + C₂) * (z : ℝ)) + (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ)) := by
            have h4 : ENNReal.ofReal ((1 + C₂) * (z : ℝ) + (z : ℝ) * Real.log (z : ℝ))
                = ENNReal.ofReal ((1 + C₂) * (z : ℝ)) + (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ)) := by
              rw [ENNReal.ofReal_add (mul_nonneg (by
                have : (0 : ℝ) ≤ C₂ := abs_nonneg _
                linarith) z.coe_nonneg) (mul_nonneg z.coe_nonneg hlogz),
                ENNReal.ofReal_mul z.coe_nonneg, ENNReal.ofReal_coe_nnreal]
            exact (ENNReal.ofReal_le_ofReal h2).trans_eq h4
          exact h3.trans le_add_self
      have hG1meas : Measurable (fun z : Time =>
          ENNReal.ofReal (((θ : ℝ) * (A : ℝ) / 2) * (z : ℝ))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_coe_nnreal_real)
      have hG2meas : Measurable (fun z : Time => ENNReal.ofReal ((1 + C₂) * (z : ℝ))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_coe_nnreal_real)
      have hsplit : (∫⁻ z in Set.Ioi (1 : Time),
            (ENNReal.ofReal (((θ : ℝ) * (A : ℝ) / 2) * (z : ℝ))
              + (ENNReal.ofReal ((1 + C₂) * (z : ℝ))
                + (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ)))) ∂ T.jumps)
          = (∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal (((θ : ℝ) * (A : ℝ) / 2) * (z : ℝ))
              ∂ T.jumps)
            + ((∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal ((1 + C₂) * (z : ℝ)) ∂ T.jumps)
              + (∫⁻ z in Set.Ioi (1 : Time), (z : Mass) * ENNReal.ofReal (Real.log (z : ℝ))
                  ∂ T.jumps)) := by
        rw [lintegral_add_left' hG1meas.aemeasurable, lintegral_add_left' hG2meas.aemeasurable]
      have hI1 : (∫⁻ z in Set.Ioi (1 : Time), (z : Mass) ∂ T.jumps) < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_set Set.Ioi_subset_Ici_self) hM'
      have hP1 : (∫⁻ z in Set.Ioi (1 : Time),
          ENNReal.ofReal (((θ : ℝ) * (A : ℝ) / 2) * (z : ℝ)) ∂ T.jumps) < ⊤ := by
        have hcong : (∫⁻ z in Set.Ioi (1 : Time),
            ENNReal.ofReal (((θ : ℝ) * (A : ℝ) / 2) * (z : ℝ)) ∂ T.jumps)
            = ENNReal.ofReal ((θ : ℝ) * (A : ℝ) / 2)
              * ∫⁻ z in Set.Ioi (1 : Time), (z : Mass) ∂ T.jumps := by
          rw [← lintegral_const_mul _ measurable_coe_nnreal_ennreal]
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro z _
          show ENNReal.ofReal ((θ : ℝ) * (A : ℝ) / 2 * (z : ℝ))
              = ENNReal.ofReal ((θ : ℝ) * (A : ℝ) / 2) * (z : Mass)
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
        exact hcong ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI1
      have hP2 : (∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal ((1 + C₂) * (z : ℝ))
          ∂ T.jumps) < ⊤ := by
        have hcong : (∫⁻ z in Set.Ioi (1 : Time), ENNReal.ofReal ((1 + C₂) * (z : ℝ))
            ∂ T.jumps)
            = ENNReal.ofReal (1 + C₂) * ∫⁻ z in Set.Ioi (1 : Time), (z : Mass) ∂ T.jumps := by
          rw [← lintegral_const_mul _ measurable_coe_nnreal_ennreal]
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro z _
          show ENNReal.ofReal ((1 + C₂) * (z : ℝ))
              = ENNReal.ofReal (1 + C₂) * (z : Mass)
          rw [ENNReal.ofReal_mul (by
            have : (0 : ℝ) ≤ C₂ := abs_nonneg _
            linarith), ENNReal.ofReal_coe_nnreal]
        exact hcong ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI1
      exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hbound)
        (hsplit ▸ ENNReal.add_lt_top.mpr ⟨hP1, ENNReal.add_lt_top.mpr ⟨hP2, hX'⟩⟩)
/-- The full bridge: `FiniteXLogX` iff the reciprocal-gap lintegral is finite
at (every) positive endpoint. -/
private theorem finiteXLogX_iff (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) (θ : Time) (hθ : 0 < θ) :
    FiniteXLogX T ↔ (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ⊤ := by
  have hM : FiniteLargeJumpFirstMoment T :=
    (Kyprianou.Ch10.Grey.finite_slope_iff_large_jump_first_moment T).mp ⟨rho, hρ⟩
  have hEq := tonelli_eval T hk rho hρ hM θ
  have stepB : FiniteXLogX T
      ↔ (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2)
            ∂volume) < ⊤ := by
    constructor
    · intro hX
      rw [hEq]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, (bridge_stepC T θ hθ hM).mpr hX⟩
    · intro hK
      rw [hEq] at hK
      exact (bridge_stepC T θ hθ hM).mp (lt_of_le_of_lt le_add_self hK)
  exact stepB.trans (bridge_stepA T hk rho hρ hρpos u hu θ hθ).symm

/-- The limiting Laplace value at parameter `θ`, in lintegral form. -/
private noncomputable def limL (T : Mechanism.Parameters) (rho : ℝ) (θ : Time) : Mass :=
  ENNReal.ofReal (rho * (θ : ℝ) / psiR T (θ : ℝ))
    * expNegMass 1 (ENNReal.ofReal rho
        * ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume)

/-- Lemma C: the conditioned Laplace transform converges to `limL`,
via part i and the subcritical tilted Laplace limit. -/
private theorem laplace_limit {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hC : HasCadlagPaths Y)
    (hCons : ConservativePopulation Y) (hT : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (hDeriv : Tendsto (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ)) atTop atTop)
    (hGrey : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂volume) < ⊤)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hCnd : IsPopulationConditioning Y rho x C)
    (θ : Time) (hθ : 0 < θ) :
    Tendsto (fun t : Time => Conditioning.conditionedLaplace C Y.process t θ)
      atTop (nhds (limL T rho θ)) := by
  have hT' := hT
  obtain ⟨u, huODE, huLap⟩ := hT
  have hProb : Conditioning.HasConditionedProbability C :=
    tilted_probability Y T hT' hk rho hρ hρpos.le x hx C hCnd
  have hCum : HasCumulant Y (fun t θ' => Real.toNNReal (u (t : ℝ) θ')) := huLap
  have hi := Kyprianou.Ch10.Draft.exercise_10_3_i Ω inferInstance Y T rho
    hB hM hC hCons hT' hρ hρpos.le hk hDeriv hGrey x hx C
    (fun t θ' => Real.toNNReal (u (t : ℝ) θ')) hCnd hProb hCum
  obtain ⟨happ, -⟩ := hi
  -- Data from the subcritical cumulant analysis.
  obtain ⟨hLow, hAnti, hvt, hLim, hSlope⟩ :=
    Kyprianou.Ch10.Grey.subcritical_cumulant_approaches_zero T u huODE hk rho hρ hρpos θ hθ
  have hψc : Continuous (psiR T) := psiR_continuous T
  have hψpos : ∀ s : ℝ, 0 < s → 0 < psiR T s := fun s hs =>
    lt_of_lt_of_le (mul_pos hρpos hs) (hLow s hs.le)
  have hGap : ∀ t : Time, Real.exp (rho * (t : ℝ)) * u (t : ℝ) θ
      = (θ : ℝ) * Real.exp (-rho * ∫ s in (u (t : ℝ) θ)..(θ : ℝ),
          (1 / (rho * s) - 1 / psiR T s)) :=
    fun t => Kyprianou.Ch10.Grey.subcritical_flow_reciprocal_gap T u huODE hψc hψpos rho
      hρpos (t : ℝ) t.coe_nonneg θ (hvt t).1
      (fun a ha b hb hab => hAnti ha hb hab)
  have hlim := Kyprianou.Ch10.Grey.subcritical_tilted_laplace_limit (psiR T) rho (θ : ℝ) (x : ℝ)
    hρpos (by exact_mod_cast hθ) hψc (fun s hs => hLow s hs.le)
    (fun t : Time => u (t : ℝ) θ) (fun t => (hvt t).1) (fun t => (hvt t).2)
    (fun a b hab => hAnti (by exact_mod_cast a.coe_nonneg) (by exact_mod_cast b.coe_nonneg)
      (by exact_mod_cast hab)) hLim hSlope hGap
  -- Identify the two functions along `atTop`.
  have hpoint : ∀ t : Time, 0 < t →
      Conditioning.conditionedLaplace C Y.process t θ
        = ENNReal.ofReal (Real.exp (-(x : ℝ) * u (t : ℝ) θ + rho * (t : ℝ))
            * psiR T (u (t : ℝ) θ) / psiR T (θ : ℝ)) := by
    intro t ht
    rw [happ t θ ht hθ]
    have hu_nn : 0 ≤ u (t : ℝ) θ := (huODE.2 (t : ℝ) t.coe_nonneg θ).1
    have hcoe : ((Real.toNNReal (u (t : ℝ) θ) : Time) : ℝ) = u (t : ℝ) θ :=
      Real.coe_toNNReal _ hu_nn
    show ENNReal.ofReal (Real.exp (-((x : ℝ) * ((Real.toNNReal (u (t : ℝ) θ) : Time) : ℝ))
        + rho * (t : ℝ)) * Mechanism.psi T (Real.toNNReal (u (t : ℝ) θ))
        / Mechanism.psi T θ)
      = ENNReal.ofReal (Real.exp (-(x : ℝ) * u (t : ℝ) θ + rho * (t : ℝ))
          * psiR T (u (t : ℝ) θ) / psiR T (θ : ℝ))
    rw [hcoe]
    congr 1
    congr 1
    · congr 1
      ring
    · show Mechanism.psi T θ = psiR T (θ : ℝ)
      show Mechanism.psi T θ = Mechanism.psi T (Real.toNNReal (θ : ℝ))
      rw [Real.toNNReal_coe]
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact (hpoint t (lt_of_lt_of_le one_pos ht)).symm

/-- The gap integrand is continuous on the positive half-line. -/
private theorem gap_continuousOn (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) :
    ContinuousOn (fun s => 1 / (rho * s) - 1 / psiR T s) (Set.Ioi (0 : ℝ)) := by
  have hψpos : ∀ s : ℝ, 0 < s → 0 < psiR T s :=
    psiR_pos T hk rho hρ hρpos u hu 1 one_pos
  have hψc : ContinuousOn (psiR T) (Set.Ioi (0 : ℝ)) := (psiR_continuous T).continuousOn
  have h1 : ContinuousOn (fun s => 1 / (rho * s)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun s hs => mul_ne_zero (ne_of_gt hρpos) (ne_of_gt hs))
  have h2 : ContinuousOn (fun s => 1 / psiR T s) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div hψc (fun s hs => (hψpos s hs).ne')
  exact h1.sub h2

/-- The gap integrand is nonnegative on the positive half-line. -/
private theorem gap_nonneg (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) :
    ∀ s : ℝ, 0 < s → 0 ≤ 1 / (rho * s) - 1 / psiR T s := by
  have hψ1 : ∀ s : ℝ, 0 ≤ s → rho * s ≤ psiR T s :=
    psiR_ge T hk rho hρ hρpos u hu 1 one_pos
  intro s hs
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hρpos hs) (hψ1 s hs.le))

/-- Under `FiniteXLogX`, `limL` has the closed form of part iv:
the lintegral becomes the Bochner integral inside the exponential. -/
private theorem limL_closed (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (θ : Time) (hθ : 0 < θ) (hX : FiniteXLogX T) :
    limL T rho θ = ENNReal.ofReal
      ((rho * (θ : ℝ) / Mechanism.psi T θ) *
        Real.exp (-rho * ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          (1 / (rho * s) - 1 / psiR T s) ∂volume)) := by
  have hI : (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ⊤ :=
    (finiteXLogX_iff T hk rho hρ hρpos u hu θ hθ).mp hX
  have hJ : (∫ s in Set.Ioc (0 : ℝ) (θ : ℝ), (1 / (rho * s) - 1 / psiR T s) ∂volume)
      = (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (θ : ℝ)))
      (f := fun s => 1 / (rho * s) - 1 / psiR T s)
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall (fun s hs => gap_nonneg T hk rho hρ hρpos u hu s hs.1)))
      (((gap_continuousOn T hk rho hρ hρpos u hu).mono
        Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
  have hψθ : psiR T (θ : ℝ) = Mechanism.psi T θ := by
    show Mechanism.psi T (Real.toNNReal (θ : ℝ)) = Mechanism.psi T θ
    rw [Real.toNNReal_coe]
  have hψnn : 0 ≤ rho * (θ : ℝ) / psiR T (θ : ℝ) := by
    have h1 : rho * (θ : ℝ) ≤ psiR T (θ : ℝ) :=
      psiR_ge T hk rho hρ hρpos u hu 1 one_pos (θ : ℝ) θ.coe_nonneg
    have h2 : 0 ≤ psiR T (θ : ℝ) := le_trans (mul_nonneg hρpos.le θ.coe_nonneg) h1
    exact div_nonneg (mul_nonneg hρpos.le θ.coe_nonneg) h2
  have hexp : expNegMass 1 (ENNReal.ofReal rho
        * ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume)
      = ENNReal.ofReal (Real.exp (-(rho
          * ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ), (1 / (rho * s) - 1 / psiR T s) ∂volume))) := by
    have hmul : ENNReal.ofReal rho
          * ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
            ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume
        = ENNReal.ofReal (rho * (∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
            (1 / (rho * s) - 1 / psiR T s) ∂volume)) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hI), ← hJ, ENNReal.ofReal_mul hρpos.le]
    rw [hmul]
    have hne : ENNReal.ofReal (rho * ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
        (1 / (rho * s) - 1 / psiR T s) ∂volume) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [expNegMass, hne, if_false]
    congr 1
    congr 1
    rw [ENNReal.toReal_ofReal (by
      apply mul_nonneg hρpos.le
      rw [hJ]
      exact ENNReal.toReal_nonneg)]
    simp
  unfold limL
  rw [hexp, ← ENNReal.ofReal_mul hψnn, hψθ, neg_mul]

/-- Lemma E: under `FiniteXLogX`, `limL T rho θ → 1` as `θ → 0+`. -/
private theorem limL_tendsto_one (T : Mechanism.Parameters) (hk : T.killing = 0)
    (rho : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hρpos : 0 < rho)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T) (hX : FiniteXLogX T) :
    Tendsto (fun θ : Time => limL T rho θ) (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 1) := by
  have hI1 : (∫⁻ s in Set.Ioc (0 : ℝ) (1 : ℝ),
      ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ⊤ := by
    have h := (finiteXLogX_iff T hk rho hρ hρpos u hu 1 one_pos).mp hX
    simpa using h
  -- (a) The gap lintegral tends to `0` at `0+`: dominated convergence along
  -- the sequence `1 / (n+1)`, then monotonicity in the endpoint.
  have hI0 : Tendsto (fun θ : Time => ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume)
      (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 0) := by
    set θseq : ℕ → Time := fun n => Real.toNNReal (1 / (n + 1 : ℝ)) with hθseq
    have hθpos : ∀ n, 0 < θseq n :=
      fun n => Real.toNNReal_pos.mpr (by positivity)
    have hθℝ : ∀ n, ((θseq n : Time) : ℝ) = 1 / (n + 1 : ℝ) := by
      intro n
      have hnn : (0:ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
      exact Real.coe_toNNReal _ hnn
    have hθlimℝ : Tendsto (fun n => ((θseq n : Time) : ℝ)) atTop (nhds 0) := by
      simp only [hθℝ]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hgap_meas : Measurable (fun s : ℝ =>
        ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.div (measurable_const.mul measurable_id)).sub
          (measurable_const.div (psiR_continuous T).measurable))
    have hseq : Tendsto (fun n : ℕ => ∫⁻ s in Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ),
        ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) atTop (nhds 0) := by
      have hDCT := tendsto_lintegral_of_dominated_convergence
        (F := fun n s => (Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ)).indicator
          (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s)
        (bound := (Set.Ioc (0 : ℝ) (1 : ℝ)).indicator
          (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)))
        (f := fun _ => 0)
        (fun n => hgap_meas.indicator measurableSet_Ioc)
        (fun n => ae_of_all _ (fun s => by
          by_cases hs : s ∈ Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ)
          · have hs1 : s ∈ Set.Ioc (0 : ℝ) (1 : ℝ) := by
              refine ⟨hs.1, le_trans hs.2 ?_⟩
              rw [hθℝ]
              have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
                have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                linarith
              exact div_le_one_of_le₀ hle1 (by positivity)
            show (Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ)).indicator
                (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s
              ≤ (Set.Ioc (0 : ℝ) (1 : ℝ)).indicator
                (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s
            exact le_of_eq (show (Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ)).indicator
                (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s
              = (Set.Ioc (0 : ℝ) (1 : ℝ)).indicator
                (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s by
              rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs1])
          · show (Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ)).indicator
                (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s
              ≤ (Set.Ioc (0 : ℝ) (1 : ℝ)).indicator
                (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s
            rw [Set.indicator_of_notMem hs]
            exact zero_le))
        (by
          rw [lintegral_indicator measurableSet_Ioc]
          exact ne_of_lt hI1)
        (ae_of_all _ (fun s => by
          by_cases hs : s ≤ 0
          · apply tendsto_atTop_of_eventually_const (i₀ := 0)
            intro n _
            rw [Set.indicator_of_notMem]
            exact fun hmem => not_lt_of_ge hs hmem.1
          · push_neg at hs
            have hev : ∀ᶠ n in atTop, ((θseq n : Time) : ℝ) < s :=
              hθlimℝ.eventually (Iio_mem_nhds hs)
            obtain ⟨N, hN⟩ := eventually_atTop.mp hev
            apply tendsto_atTop_of_eventually_const (i₀ := N)
            intro n hn
            rw [Set.indicator_of_notMem]
            exact fun hmem => not_le_of_gt (hN n hn) hmem.2))
      have hfun : (fun n : ℕ => ∫⁻ s, (Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ)).indicator
            (fun s => ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s)) s ∂volume)
          = fun n : ℕ => ∫⁻ s in Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ),
            ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume :=
        funext (fun n => lintegral_indicator measurableSet_Ioc _)
      rw [hfun] at hDCT
      simpa using hDCT
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε' : ∀ᶠ n in atTop, (∫⁻ s in Set.Ioc (0 : ℝ) ((θseq n : Time) : ℝ),
        ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) < ε :=
      hseq.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hε'
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨((θseq N : Time) : ℝ), by exact_mod_cast hθpos N, fun θ hθdist _ => ?_⟩
    have hθN : θ < θseq N := by
      rw [NNReal.dist_eq] at hθdist
      simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg θ.coe_nonneg] at hθdist
      exact_mod_cast hθdist
    exact (lt_of_le_of_lt
      (lintegral_mono_set (Set.Ioc_subset_Ioc_right (by exact_mod_cast hθN.le)))
        (hN N le_rfl)).le
  -- (b) The exponential factor tends to `1`.
  have hB : Tendsto (fun θ : Time => expNegMass 1 (ENNReal.ofReal rho
        * ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume))
      (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 1) := by
    have h1 : Tendsto (fun θ : Time => ENNReal.ofReal rho
          * ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
            ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume)
        (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 0) := by
      have h := ENNReal.Tendsto.const_mul hI0 (a := ENNReal.ofReal rho)
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using h
    have h2 := ((Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 one_pos).1).tendsto 0
    have h3 := h2.comp h1
    have h4 : expNegMass 1 (0 : Mass) = 1 := by
      simp [expNegMass]
    rwa [h4] at h3
  -- (c) The prefactor tends to `1`, via the right slope of `psi` at `0`.
  have hA : Tendsto (fun θ : Time => ENNReal.ofReal (rho * (θ : ℝ) / psiR T (θ : ℝ)))
      (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 1) := by
    have hslope : Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
        (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds rho) := by
      have h : Tendsto (fun θ : Time => ((Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ) : EReal))
          (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds (rho : EReal)) := hρ
      have hfun : ∀ θ : Time, ((Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ) : EReal)
          = ((Mechanism.psi T θ / (θ : ℝ) : ℝ) : EReal) := by
        intro θ
        rw [psi_zero_of_no_killing T hk]
        simp [EReal.coe_div]
      exact EReal.tendsto_coe.mp (Tendsto.congr hfun h)
    have hdiv : Tendsto (fun θ : Time => rho / (Mechanism.psi T θ / (θ : ℝ)))
        (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 1) := by
      have h : Tendsto (fun θ : Time => rho / (Mechanism.psi T θ / (θ : ℝ)))
          (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds (rho / rho)) :=
        tendsto_const_nhds.div hslope (ne_of_gt hρpos)
      rwa [div_self (ne_of_gt hρpos)] at h
    have hreal : Tendsto (fun θ : Time => rho * (θ : ℝ) / psiR T (θ : ℝ))
        (nhdsWithin (0 : Time) (Set.Ioi 0)) (nhds 1) := by
      apply Tendsto.congr' _ hdiv
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      rw [div_div_eq_mul_div]
      congr 1
      show Mechanism.psi T θ = psiR T (θ : ℝ)
      show Mechanism.psi T θ = Mechanism.psi T (Real.toNNReal (θ : ℝ))
      rw [Real.toNNReal_coe]
    have h := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hreal
    rw [ENNReal.ofReal_one] at h
    exact h
  -- Product of the two factors.
  have h := ENNReal.Tendsto.mul hA (Or.inl one_ne_zero) hB (Or.inl one_ne_zero)
  have hfun : (fun θ : Time => ENNReal.ofReal (rho * (θ : ℝ) / psiR T (θ : ℝ))
        * expNegMass 1 (ENNReal.ofReal rho
          * ∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
            ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume))
      = fun θ : Time => limL T rho θ := funext (fun θ => rfl)
  rwa [hfun, mul_one] at h

theorem solution : Kyprianou.Ch10.StageD1Certificates.certExercise10_3_iv := by
  intro Ω m Y T rho hB hM hC hCons hT hρ hρnn hk hDeriv hGrey hρpos x hx C hCnd
  have hT' := hT
  obtain ⟨u, huODE, huLap⟩ := hT
  constructor
  · -- The non-`FiniteXLogX` branch: the conditioned mass escapes to infinity.
    intro hX b
    have hlim1 := laplace_limit Y T hB hM hC hCons hT' hk rho hρ hρpos hDeriv hGrey
      x hx C hCnd 1 one_pos
    have hI1top : (∫⁻ s in Set.Ioc (0 : ℝ) ((1 : Time) : ℝ),
        ENNReal.ofReal (1 / (rho * s) - 1 / psiR T s) ∂volume) = ⊤ := by
      by_contra hne
      exact hX ((finiteXLogX_iff T hk rho hρ hρpos u huODE 1 one_pos).mpr
        (lt_top_iff_ne_top.mpr hne))
    have hL1 : limL T rho 1 = 0 := by
      unfold limL
      rw [hI1top]
      have hρne : ENNReal.ofReal rho ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero]
        exact not_le.mpr hρpos
      rw [ENNReal.mul_top hρne, expNegMass_positive_infinity, mul_zero]
    rw [hL1] at hlim1
    exact Kyprianou.Ch10.Grey.laplace_vanishes_implies_escape C.tilted Y.process
      (fun t => Y.measurable_coordinate t) atTop hlim1 b
  · -- The `FiniteXLogX` branch: weak convergence to the law with the stated
    -- Laplace transform, via the Laplace weak-convergence bridge.
    intro hX
    have hProb : Conditioning.HasConditionedProbability C :=
      tilted_probability Y T hT' hk rho hρ hρnn x hx C hCnd
    haveI : IsProbabilityMeasure C.tilted := ⟨hProb⟩
    set P : Time → ProbabilityMeasure Mass := fun t =>
      ⟨(C.tilted).map (Y.process t),
        (C.tilted).isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable⟩ with hP
    have hLapP : ∀ θ : Time, 0 < θ →
        Tendsto (fun t => ∫⁻ z, expNegMass θ z ∂(P t : Measure Mass))
          atTop (nhds (limL T rho θ)) := by
      intro θ hθ
      have hfun : ∀ t : Time, (∫⁻ z, expNegMass θ z ∂(P t : Measure Mass))
          = Conditioning.conditionedLaplace C Y.process t θ := by
        intro t
        show (∫⁻ z, expNegMass θ z ∂((C.tilted).map (Y.process t))) = _
        rw [lintegral_map
          (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous θ hθ).1.measurable
          (Y.measurable_coordinate t)]
        rfl
      exact Tendsto.congr (fun t => (hfun t).symm)
        (laplace_limit Y T hB hM hC hCons hT' hk rho hρ hρpos hDeriv hGrey
          x hx C hCnd θ hθ)
    obtain ⟨Q, hQconv, hQtop, hQLap⟩ :=
      Kyprianou.Ch10.Grey.population_laplace_weak_convergence P atTop (limL T rho)
        hLapP (limL_tendsto_one T hk rho hρ hρpos u huODE hX)
    refine ⟨(Q : Measure Mass), inferInstance, hQtop, fun θ hθ => ⟨?_, ?_⟩, ?_⟩
    · have h1 := laplace_limit Y T hB hM hC hCons hT' hk rho hρ hρpos hDeriv hGrey
        x hx C hCnd θ hθ
      rwa [← hQLap θ hθ] at h1
    · rw [hQLap θ hθ]
      exact limL_closed T hk rho hρ hρpos u huODE θ hθ hX
    · intro f hf hfb
      obtain ⟨K, hK⟩ := hfb
      have hK0 : (0 : ℝ) ≤ K := le_trans (abs_nonneg (f 0)) (hK 0)
      let F : BoundedContinuousFunction Mass ℝ :=
        ⟨⟨f, hf⟩, ⟨2 * K, by
        intro a b
        show dist (f a) (f b) ≤ 2 * K
        rw [Real.dist_eq, sub_eq_add_neg]
        refine le_trans (abs_add_le (f a) (-(f b))) ?_
        rw [abs_neg]
        have ha := hK a
        have hb := hK b
        linarith⟩⟩
      have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQconv) F
      have hfun : ∀ t : Time, (∫ z, F z ∂(P t : Measure Mass))
          = ∫ ω, f (Y.process t ω) ∂ C.tilted := by
        intro t
        show (∫ z, f z ∂((C.tilted).map (Y.process t)))
            = ∫ ω, f (Y.process t ω) ∂ C.tilted
        rw [integral_map (Y.measurable_coordinate t).aemeasurable
          hf.aestronglyMeasurable]
      have hlim : (∫ z, F z ∂(Q : Measure Mass)) = ∫ m, f m ∂(Q : Measure Mass) :=
        integral_congr_ae (ae_of_all _ (fun z => rfl))
      rw [hlim] at hweak
      exact Tendsto.congr hfun hweak
