-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.unit_interval_weak_convergence_of_moments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:18:30.602182+00:00
-- url     : https://prove2.me/submissions/ff1bac01-49fd-452a-8c94-d9eaf2dccd4e

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter ContinuousMap Polynomial
open scoped Topology unitInterval
set_option autoImplicit false

theorem solution (μs : ℕ → FiniteMeasure I) (μ : FiniteMeasure I)
    (hMom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : I, (x : ℝ)^k ∂(μs n : Measure I)) atTop
        (𝓝 (∫ x : I, (x : ℝ)^k ∂(μ : Measure I)))) :
    Tendsto μs atTop (𝓝 μ) := by
  have intC (ν : FiniteMeasure I) (f : C(I, ℝ)) : Integrable f (ν : Measure I) :=
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  have hP (p : ℝ[X]) : Tendsto (fun n => ∫ x : I, p.eval (x : ℝ) ∂(μs n : Measure I))
      atTop (𝓝 (∫ x : I, p.eval (x : ℝ) ∂(μ : Measure I))) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      have hi (ν : FiniteMeasure I) (p : ℝ[X]) :
          Integrable (fun x : I => p.eval (x : ℝ)) (ν : Measure I) :=
        intC ν (Polynomial.toContinuousMapOnAlgHom _ p)
      simpa only [eval_add, integral_add (hi _ _) (hi _ _)] using hf.add hg
    | monomial k r =>
      simpa only [eval_monomial, integral_const_mul] using (hMom k).const_mul r
  let M := (μ : Measure I).real univ + 1
  have hM : 0 < M := by dsimp [M]; exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hMass := hMom 0
  simp only [pow_zero,integral_const,smul_eq_mul,mul_one] at hMass
  have hB : ∀ᶠ n in atTop, (μs n : Measure I).real univ ≤ M :=
    ((tendsto_order.1 hMass).2 M (lt_add_one _)).mono (fun _ hn => hn.le)
  have hBμ : (μ : Measure I).real univ ≤ M := le_add_of_nonneg_right zero_le_one
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro bf
  let f : C(I, ℝ) := bf.toContinuousMap
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := ε/(4*M)
  have hr : 0 < r := div_pos hε (by positivity)
  have hcl : f ∈ closure (polynomialFunctions I : Set C(I, ℝ)) := by
    change f ∈ ((polynomialFunctions I).topologicalClosure : Set C(I, ℝ))
    rw [polynomialFunctions_closure_eq_top']
    trivial
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.1 hcl r hr
  rw [polynomialFunctions_coe] at hg
  obtain ⟨p,hp⟩ := hg
  have hPN : Tendsto (fun n => ∫ x : I, g x ∂(μs n : Measure I))
      atTop (𝓝 (∫ x : I, g x ∂(μ : Measure I))) := by
    rw [← hp]
    exact hP p
  have hFG : ‖f-g‖ ≤ r := by simpa only [dist_eq_norm] using hfg.le
  have hErr (ν : FiniteMeasure I) (hv : (ν : Measure I).real univ ≤ M) :
      dist (∫ x : I, f x ∂(ν : Measure I)) (∫ x : I, g x ∂(ν : Measure I)) ≤ M*r := by
    rw [dist_eq_norm,← integral_sub (intC ν f) (intC ν g)]
    exact (norm_integral_le_of_norm_le_const (C := r)
      (Eventually.of_forall (fun x => ((f-g).norm_coe_le_norm x).trans hFG))).trans
      (by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right hv hr.le)
  have hNear := Metric.tendsto_nhds.1 hPN (ε/4) (by linarith)
  have hεr : M*r = ε/4 := by dsimp [r]; field_simp [hM.ne']
  filter_upwards [hNear,hB] with n hn hnM
  change dist (∫ x : I, f x ∂(μs n : Measure I)) (∫ x : I, f x ∂(μ : Measure I)) < ε
  have h1 := hErr (μs n) hnM
  have h2 := hErr μ hBμ
  rw [hεr] at h1 h2
  have H := dist_triangle (∫ x : I, f x ∂(μs n : Measure I)) (∫ x : I, g x ∂(μs n : Measure I))
    (∫ x : I, f x ∂(μ : Measure I))
  have J := dist_triangle (∫ x : I, g x ∂(μs n : Measure I)) (∫ x : I, g x ∂(μ : Measure I))
    (∫ x : I, f x ∂(μ : Measure I))
  rw [dist_comm (∫ x : I, g x ∂(μ : Measure I))] at J
  linarith
