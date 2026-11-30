-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertUncompensatedFiniteRegionWeakLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:34:18.495237+00:00
-- url     : https://prove2.me/submissions/1131a1fb-69a6-443a-81ff-aeb46576ddd5

import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Finite-region compound Poisson marginals converge to the uncompensated Lévy marginal. -/
theorem solution (nu : Measure Real) (t : NNReal)
    (B : Nat → Set Real) (hB : ∀ n, MeasurableSet (B n))
    (hfin : ∀ n, nu (B n) < ⊤)
    (hcover : ∀ᵐ x ∂nu, ∀ᶠ n in atTop, x ∈ B n)
    (mu : ProbabilityMeasure Real)
    (hint : ∀ q : Real, Integrable
      (fun x : Real => Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) nu)
    (hchar : ∀ q : Real, charFun (mu : Measure Real) q =
      Complex.exp ((t : Complex) *
        ∫ x, (Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) ∂nu)) :
    ∃ Q : Nat → ProbabilityMeasure Real,
      (∀ n, (Q n : Measure Real) =
        KSATSingleFlip.Connect.compoundPoisson ((t : ENNReal) • nu.restrict (B n))) ∧
      Tendsto Q atTop (𝓝 mu) := by
  let v (n : Nat) : Measure Real := (t : ENNReal) • nu.restrict (B n)
  have hv (n : Nat) : IsFiniteMeasure (v n) := by
    constructor
    simp only [v, Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hfin n)
  let Q (n : Nat) : ProbabilityMeasure Real :=
    letI := hv n
    ⟨KSATSingleFlip.Connect.compoundPoisson (v n),
      ⟨KSATSingleFlip.Connect.compound_poisson_probability (v n)⟩⟩
  refine ⟨Q,fun n => rfl,?_⟩
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro q
  let f (x : Real) := Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1
  have hf : Integrable f nu := hint q
  have hdc : Tendsto (fun n => ∫ x in B n, f x ∂nu) atTop (𝓝 (∫ x, f x ∂nu)) := by
    simp_rw [← integral_indicator (hB _)]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖f x‖)
    · exact Eventually.of_forall fun n => (hf.indicator (hB n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ B n <;> simp [indicator_of_mem,indicator_of_notMem,hx]
    · exact hf.norm
    · filter_upwards [hcover] with x hx
      have hconst : Tendsto (fun _ : Nat => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
      apply hconst.congr'
      filter_upwards [hx] with n hn
      simp [indicator_of_mem hn]
  have hQ (n : Nat) : charFun (Q n : Measure Real) q =
      Complex.exp ((t : Complex) * ∫ x in B n, f x ∂nu) := by
    letI := hv n
    change charFun (KSATSingleFlip.Connect.compoundPoisson (v n)) q = _
    rw [Kyprianou.Ch03.momentCompoundPoissonCharFunV1]
    change Complex.exp (∫ x, f x ∂v n) = _
    rw [show v n = (t : ENNReal) • nu.restrict (B n) from rfl,
      integral_smul_measure, ENNReal.coe_toReal]
    congr 1
  simp_rw [hQ]
  rw [hchar q]
  exact Complex.continuous_exp.continuousAt.tendsto.comp (hdc.const_mul (t : Complex))
