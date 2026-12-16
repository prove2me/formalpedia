-- Prove2me | Definitions.hex_57.hex_39.Def_Chemotaxis_PDE_Interval_WeightedCoefficientSpace
-- name    : Chemotaxis_PDE_Interval_WeightedCoefficientSpace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:56:05.863132+00:00
-- url     : https://prove2.me/theorems/57394f3e-0683-5942-8355-0d1d8bf2d792
-- title:
--   Weighted Neumann Coefficients in a Hilbert Sequence Space
-- statement:
--   Let $\lambda_n(L)$ denote the Neumann eigenvalue of index $n\in\mathbb N$. For real $L$ and $\sigma$ and a complex sequence $a=(a_n)$, define the weighted coefficients and the corresponding energy terms by
--   $$
--   b_n=(1+\lambda_n(L))^\sigma a_n,\qquad E_n=\lvert b_n\rvert^2.
--   $$
--   If $\sum_{n\geq 0}E_n<\infty$, then $b$ belongs to the complete Hilbert space $\ell^2(\mathbb N;\mathbb C)$ and satisfies
--   $$
--   \lVert b\rVert_{\ell^2}=\left(\sum_{n\geq 0}E_n\right)^{1/2}.
--   $$
--   Coordinate evaluation $b\mapsto b_n$ is a continuous real-linear map bounded in norm by $1$. On a measure space $(X,\mu)$, if the energy series is summable at every $x\in X$ and each coefficient function $x\mapsto a_n(x)$ agrees almost everywhere with a measurable function, then $x\mapsto b(x)$ is almost everywhere strongly measurable. For any $f\colon\mathbb R\to\ell^2(\mathbb N;\mathbb C)$ that is Bochner integrable on the interval with endpoints $u,v\in\mathbb R$, and for every $n\in\mathbb N$, one has
--   $$
--   \left(\int_u^v f(s)\,ds\right)_n=\int_u^v f_n(s)\,ds.
--   $$
--
--   The weighting identifies the fractional-power energy norm with the ordinary Hilbert sequence norm. The measurability and coordinate identities allow the time integral in the Duhamel formula to be treated as a Bochner integral whose coordinates are the corresponding scalar integrals.
-- source:
--   Chemotaxis/PDE/Interval/WeightedCoefficientSpace.lean, lines 16-127, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_23.hex_0f.Def_Chemotaxis_PDE_Interval_FractionalPowerSpace
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open MeasureTheory
open Filter
open scoped ENNReal
noncomputable section
/-- The ambient complete Hilbert sequence space used for Bochner-Duhamel
integration. -/
abbrev CoeffL2 := lp (fun _ : ℕ => ℂ) 2
/-- Multiplication by the square root of the fractional-power energy weight. -/
def weightedCoeffSequence (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((1 + neumannEigenvalue L n) ^ sigma : ℝ) * a n
theorem weightedCoeffSequence_norm_sq
    (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ‖weightedCoeffSequence L sigma a n‖ ^ 2 =
      fractionalPowerEnergyTerm L sigma a n := by
  have hbase : 0 < 1 + neumannEigenvalue L n :=
    one_add_neumannEigenvalue_pos L n
  simp only [weightedCoeffSequence, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hbase sigma)]
  unfold fractionalPowerEnergyTerm fractionalPowerWeight
  rw [mul_pow]
  congr 1
  rw [show 2 * sigma = sigma * 2 by ring, Real.rpow_mul hbase.le]
  simp [pow_two]
/-- A weighted-energy coefficient family as an element of complete `ell^2`. -/
def weightedCoeffToLp
    (L sigma : ℝ) (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n) :
    CoeffL2 :=
  ⟨weightedCoeffSequence L sigma a, by
    apply memℓp_gen
    simpa [weightedCoeffSequence_norm_sq] using ha⟩
@[simp] theorem weightedCoeffToLp_apply
    (L sigma : ℝ) (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n)
    (n : ℕ) :
    weightedCoeffToLp L sigma a ha n = weightedCoeffSequence L sigma a n :=
  rfl
/-- Its sequence norm is exactly the square root of the weighted energy. -/
theorem norm_weightedCoeffToLp
    (L sigma : ℝ) (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n) :
    ‖weightedCoeffToLp L sigma a ha‖ =
      Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm L sigma a n) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  rw [show (∑' n : ℕ, ‖weightedCoeffToLp L sigma a ha n‖ ^ 2) =
      ∑' n : ℕ, fractionalPowerEnergyTerm L sigma a n by
    apply tsum_congr
    intro n
    exact weightedCoeffSequence_norm_sq L sigma a n]
  exact (Real.sqrt_eq_rpow _).symm
/-- Coordinate evaluation on `ell^2`, as a real continuous linear map for
Bochner integration over real time. -/
def coeffL2EvalCLM (n : ℕ) : CoeffL2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => a n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      have hsimpa := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) a n
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [one_mul, ge_iff_le] at hsimpa ⊢; exact hsimpa))
/-- Almost-everywhere coordinate measurability is sufficient for an
`ell^2`-valued coefficient family.  This form is designed for interval
integrals, where endpoint values may be replaced without affecting the
Bochner integral. -/
theorem aestronglyMeasurable_weightedCoeffToLp_of_ae
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (L sigma : ℝ) (a : X → ℕ → ℂ)
    (ha : ∀ x, Summable fun n : ℕ =>
      fractionalPowerEnergyTerm L sigma (a x) n)
    (hmeas : ∀ n, AEStronglyMeasurable
      (fun x => weightedCoeffSequence L sigma (a x) n) μ) :
    AEStronglyMeasurable
      (fun x => weightedCoeffToLp L sigma (a x) (ha x)) μ := by
  let target : X → CoeffL2 := fun x =>
    weightedCoeffToLp L sigma (a x) (ha x)
  let approx : ℕ → X → CoeffL2 := fun N x =>
    Finset.sum (Finset.range N) (fun n =>
      lp.single (E := fun _ : ℕ => ℂ) 2 n
        (weightedCoeffSequence L sigma (a x) n))
  have happ : ∀ N, AEStronglyMeasurable (approx N) μ := by
    intro N
    let term : ℕ → X → CoeffL2 := fun n x =>
      lp.single (E := fun _ : ℕ => ℂ) 2 n
        (weightedCoeffSequence L sigma (a x) n)
    have hterm : ∀ n, AEStronglyMeasurable (term n) μ := by
      intro n
      exact (lp.singleContinuousLinearMap ℂ (fun _ : ℕ =>
        ℂ) 2 n).continuous.comp_aestronglyMeasurable
        (hmeas n)
    have hsum := Finset.aestronglyMeasurable_fun_sum
      (f := term) (Finset.range N) (fun n _hn => hterm n)
    simpa [approx, term] using hsum
  apply aestronglyMeasurable_of_tendsto_ae atTop happ
  filter_upwards [] with x
  have hsum := lp.hasSum_single (E := fun _ : ℕ => ℂ)
    (p := (2 : ℝ≥0∞)) (by norm_num) (target x)
  simpa [approx, target] using hsum.tendsto_sum_nat
/-- Coordinate extraction commutes with an `ell^2`-valued interval integral. -/
theorem coeffL2_intervalIntegral_apply
    {f : ℝ → CoeffL2} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (n : ℕ) :
    (∫ s in a..b, f s ∂volume) n = ∫ s in a..b, f s n ∂volume := by
  have hcomm := (coeffL2EvalCLM n).intervalIntegral_comp_comm hf
  have hsimpa := hcomm.symm
  exact hsimpa
end
end Chemotaxis.PDE
end


