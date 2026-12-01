-- Prove2me | solution 1 for OAI.DefocusingNLS.gaussian_blowup
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T22:38:37.940191+00:00
-- url     : https://prove2.me/submissions/4fef928f-31b7-468d-bed2-cdeefc044831
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Theorems.hex_5a.hex_9e.Thm_OAI_DefocusingNLS_stable_blowup

section
section
namespace OAI

/-!
# Positivity of finite Gaussian Fourier blocks

A finite list of independent nondegenerate complex Gaussians charges every
nonempty open coefficient set. Multiplication by any nonzero Fourier weights
preserves that property. This is the finite-block ingredient in the Gaussian
support argument for Corollary 1.2 of the stable defocusing NLS manuscript.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DefocusingNLS

/-- A nondegenerate real Gaussian is positive on nonempty open sets. -/
theorem gaussianReal_isOpenPosMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure



/-- Real and imaginary nondegeneracy give full topological support on `ℂ`. -/
theorem complexGaussian_isOpenPosMeasure {v : ℝ≥0} (hv : v ≠ 0) :
    (complexGaussian v).IsOpenPosMeasure := by
  let := gaussianReal_isOpenPosMeasure 0 hv
  exact Complex.equivRealProdCLM.symm.continuous.isOpenPosMeasure_map
    Complex.equivRealProdCLM.symm.surjective

/-- The independent finite Fourier block has full support. -/
theorem finite_complexGaussian_isOpenPosMeasure {ι : Type*} [Fintype ι]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi (fun _ : ι => complexGaussian v)).IsOpenPosMeasure := by
  let := complexGaussian_isOpenPosMeasure hv
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

/-- Multiplying each finite Fourier coefficient by a nonzero weight preserves
full support. In particular all polynomial Fourier-decay weights qualify. -/
theorem weighted_finite_complexGaussian_isOpenPosMeasure
    {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : v ≠ 0)
    (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) :
    ((Measure.pi (fun _ : ι => complexGaussian v)).map
      (fun z : ι → ℂ => fun i => w i * z i)).IsOpenPosMeasure := by
  let := finite_complexGaussian_isOpenPosMeasure (ι := ι) hv
  have hcont : Continuous (fun z : ι → ℂ => fun i => w i * z i) := by
    fun_prop
  apply hcont.isOpenPosMeasure_map
  intro z
  refine ⟨fun i => (w i)⁻¹ * z i, ?_⟩
  funext i
  simp [hw i]

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Second moments of the complex Fourier coefficients

The complex Gaussian used for finite Fourier blocks has second moment twice
the variance of one real coordinate. This includes the zero-variance case.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

/-- The nonnegative second moment of a centered real Gaussian. -/
theorem real_gaussian_second_moment (v : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v) = v := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).ofReal_variance_eq
  rw [evariance_eq_lintegral_ofReal] at h
  simpa using h.symm

/-- A complex coefficient with independent real/imaginary variance `v` has
squared-modulus expectation `2*v`. -/
theorem complex_gaussian_second_moment (v : ℝ≥0) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) ∂complexGaussian v) = 2 * v := by
  rw [complexGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have hnorm (p : ℝ × ℝ) :
      ‖Complex.equivRealProdCLM.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.equivRealProdCLM_symm_apply, pow_two]
  simp_rw [hnorm, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left (by fun_prop)]
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp [real_gaussian_second_moment, two_mul]

/-- The standard complex Gaussian has unit squared-modulus expectation. -/
theorem standard_complex_gaussian_normSq_moment :
    (∫⁻ z : ℂ, ENNReal.ofReal (Complex.normSq z) ∂complexGaussian (1 / 2)) = 1 := by
  have h := complex_gaussian_second_moment (1 / 2)
  norm_num [Complex.normSq_eq_norm_sq] at h ⊢
  exact h.trans (ENNReal.mul_inv_cancel (by norm_num) (by simp))

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Almost sure finiteness of a random Fourier energy

The Tonelli step used to turn summable expected squared Sobolev coefficients
into almost sure finite Sobolev energy. This lemma does not identify the NLS
flow or assert its existence.
-/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

/-- Summable bounds on the expectations of nonnegative terms imply almost
sure finiteness of their sum. Independence is not needed for this step. -/
theorem ae_tsum_lt_top_of_summable_expectations
    {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ι → Ω → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (w : ι → ℝ) (hw : Summable w)
    (hbound : ∀ i, ∫⁻ ω, F i ω ∂μ ≤ ENNReal.ofReal (w i)) :
    ∀ᵐ ω ∂μ, (∑' i, F i ω) < ∞ := by
  have hfinite : ∫⁻ ω, (∑' i, F i ω) ∂μ < ∞ := by
    rw [lintegral_tsum (fun i => (hF i).aemeasurable)]
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) hw.tsum_ofReal_lt_top
  exact ae_lt_top (Measurable.tsum hF) hfinite.ne

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Summability of the twelve-dimensional Gaussian Sobolev variances

The exponent restriction in Corollary 1.2 is exactly `α > k + 6`.
We use the Euclidean integer lattice, defined as the integer span of the
standard orthonormal basis, and the existing lattice p-series theorem.
-/

namespace DefocusingNLS




/-- The frequency lattice has integer rank twelve. -/
theorem frequencyLattice_rank : Module.finrank ℤ frequencyLattice = 12 := by
  rw [ZLattice.rank ℝ frequencyLattice]
  exact finrank_euclideanSpace_fin

/-- The square Sobolev weights of the Gaussian coefficients are summable.
The lattice norm here is the Euclidean norm, as in the manuscript. -/
theorem summable_sobolev_variances (k α : ℝ) (hα : k + 6 < α) :
    Summable (fun n : frequencyLattice => (1 + ‖n‖ ^ 2) ^ (k - α)) := by
  classical
  have hexp : k - α < 0 := by linarith
  have hlattice : Summable (fun n : frequencyLattice => ‖n‖ ^ (2 * (k - α))) := by
    apply ZLattice.summable_norm_rpow frequencyLattice
    rw [frequencyLattice_rank]
    norm_num
    linarith
  have hsingle : Summable (fun n : frequencyLattice => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 1).summable
  apply Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) _
    (hsingle.add hlattice)
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow (by linarith : 2 * (k - α) ≠ 0)]
  · have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
    simp only [hn, ↓reduceIte, zero_add]
    calc
      (1 + ‖n‖ ^ 2) ^ (k - α) ≤ (‖n‖ ^ 2) ^ (k - α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp.le
      _ = ‖n‖ ^ (2 * (k - α)) := by
        rw [Real.rpow_mul (norm_nonneg n)]
        norm_num

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS


instance : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

/-- Every coordinate has the standard complex Gaussian law. -/
theorem fourierGaussianLaw_map_eval (n : frequencyLattice) :
    fourierGaussianLaw.map (fun g => g n) = complexGaussian (1 / 2) :=
  Measure.infinitePi_map_eval _ n

theorem fourierGaussian_coordinate_second_moment (n : frequencyLattice) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (g n)) ∂fourierGaussianLaw) = 1 := by
  rw [← lintegral_map (f := fun z : ℂ => ENNReal.ofReal (Complex.normSq z))
    (g := fun g : frequencyLattice → ℂ => g n) (by fun_prop) (by fun_prop),
    fourierGaussianLaw_map_eval]
  exact standard_complex_gaussian_normSq_moment


theorem sobolevVariance_nonneg (k α : ℝ) (n : frequencyLattice) :
    0 ≤ sobolevVariance k α n := by
  exact Real.rpow_nonneg (by positivity) _

/-- Almost-sure finite weighted Fourier energy. -/
theorem ae_summable_gaussian_sobolev_energy (k α : ℝ) (hα : k + 6 < α) :
    ∀ᵐ g ∂fourierGaussianLaw,
      Summable (fun n => sobolevVariance k α n * Complex.normSq (g n)) := by
  have hfinite := ae_tsum_lt_top_of_summable_expectations
    (μ := fourierGaussianLaw)
    (fun n g => ENNReal.ofReal (sobolevVariance k α n) *
      ENNReal.ofReal (Complex.normSq (g n)))
    (by intro n; fun_prop)
    (sobolevVariance k α) (summable_sobolev_variances k α hα)
    (by
      intro n
      rw [lintegral_const_mul _ (by fun_prop), fourierGaussian_coordinate_second_moment,
        mul_one])
  filter_upwards [hfinite] with g hg
  have hs := ENNReal.summable_toReal hg.ne
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sobolevVariance_nonneg k α _),
    ENNReal.toReal_ofReal (Complex.normSq_nonneg _)] using hs


/-- These are exactly the `⟨n⟩^(k-α)`-weighted coordinates of the manuscript. -/
theorem weightedGaussianCoefficient_eq_rpow (k α : ℝ)
    (g : frequencyLattice → ℂ) (n : frequencyLattice) :
    weightedGaussianCoefficient k α g n =
      (1 + ‖n‖ ^ 2) ^ ((k - α) / 2) • g n := by
  unfold weightedGaussianCoefficient sobolevVariance
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

theorem weightedGaussianCoefficient_norm_sq (k α : ℝ)
    (g : frequencyLattice → ℂ) (n : frequencyLattice) :
    ‖weightedGaussianCoefficient k α g n‖ ^ 2 =
      sobolevVariance k α n * Complex.normSq (g n) := by
  rw [weightedGaussianCoefficient, norm_smul, mul_pow,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sobolevVariance_nonneg k α n), Complex.normSq_eq_norm_sq]

/-- The weighted coefficient sequence lies in `ℓ²` almost surely. -/
theorem ae_mem_l2_gaussian_coefficients (k α : ℝ) (hα : k + 6 < α) :
    ∀ᵐ g ∂fourierGaussianLaw, Memℓp (weightedGaussianCoefficient k α g) 2 := by
  filter_upwards [ae_summable_gaussian_sobolev_energy k α hα] with g hg
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    weightedGaussianCoefficient_norm_sq] using hg

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# A measurable Hilbert-valued realization of the Fourier series

The weighted coefficients are realized in the standard `ℓ²` Hilbert model of
the Sobolev norm. The realization is a measurable sum of coordinate vectors,
and agrees almost surely with the prescribed coefficients.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

noncomputable section

namespace DefocusingNLS


/-- Finite coordinate vectors have dense complex span, so this Hilbert model
is separable. -/
instance : SeparableSpace FourierL2 := by
  let S : Set FourierL2 := Set.range (fun n => lp.single 2 n (1 : ℂ))
  have hs : TopologicalSpace.IsSeparable S := (Set.countable_range _).isSeparable
  have hspan := hs.span (R := ℂ)
  apply TopologicalSpace.isSeparable_univ_iff.mp
  apply hspan.closure.mono
  intro f _
  change f ∈ (Submodule.span ℂ S).topologicalClosure
  apply (Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f)
  apply Eventually.of_forall
  intro J
  apply Submodule.sum_mem
  intro n _
  apply (Submodule.span ℂ S).le_topologicalClosure
  have h : lp.single 2 n (1 : ℂ) ∈ Submodule.span ℂ S :=
    Submodule.subset_span ⟨n, rfl⟩
  simpa only [← lp.single_smul, smul_eq_mul, mul_one] using
    (Submodule.span ℂ S).smul_mem (f n) h



theorem measurable_weightedGaussianVector (k α : ℝ) :
    Measurable (weightedGaussianVector k α) := by
  apply Measurable.tsum
  intro n
  apply (lp.isometry_single (p := 2) n).continuous.measurable.comp
  unfold weightedGaussianCoefficient
  fun_prop

/-- In the summable range, the measurable realization has precisely the
prescribed Fourier coefficients almost surely. -/
theorem ae_weightedGaussianVector_coefficients (k α : ℝ) (hα : k + 6 < α) :
    ∀ᵐ g ∂fourierGaussianLaw, ∀ n,
      weightedGaussianVector k α g n = weightedGaussianCoefficient k α g n := by
  filter_upwards [ae_mem_l2_gaussian_coefficients k α hα] with g hg
  have hsum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (⟨weightedGaussianCoefficient k α g, hg⟩ : FourierL2)
  intro n
  exact congrArg (fun f : FourierL2 => f n) hsum.tsum_eq


/-- Undoing the Sobolev weight gives exactly `gₙ / ⟨n⟩^α`. -/
theorem ae_sobolevFourierCoefficient (k α : ℝ) (hα : k + 6 < α) :
    ∀ᵐ g ∂fourierGaussianLaw, ∀ n,
      sobolevFourierCoefficient k (weightedGaussianVector k α g) n =
        (1 + ‖n‖ ^ 2) ^ (-α / 2) • g n := by
  filter_upwards [ae_weightedGaussianVector_coefficients k α hα] with g hg
  intro n
  rw [sobolevFourierCoefficient, hg, weightedGaussianCoefficient_eq_rpow,
    smul_smul, ← Real.rpow_add (by positivity)]
  congr 2
  ring


instance (k α : ℝ) : IsProbabilityMeasure (weightedGaussianLaw k α) := by
  unfold weightedGaussianLaw
  exact Measure.isProbabilityMeasure_map (measurable_weightedGaussianVector k α).aemeasurable

end DefocusingNLS

end

end OAI
end
end

section
section
namespace OAI

/-!
# Independent finite heads and infinite tails

The restrictions of a product sample to disjoint index sets are independent.
For complex Gaussian coordinates, every nonempty open weighted finite-head
event has positive probability. These facts apply to any countable Fourier
indexing, including the twelve-dimensional frequency lattice.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DefocusingNLS

/-- Product coordinates on disjoint sets remain independent as entire vectors,
including when one of the index sets is infinite. -/
theorem independent_product_restrictions {ι X : Type*} [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (S T : Set ι) (hST : Disjoint S T) :
    IndepFun S.domRestrict T.domRestrict (Measure.infinitePi μ) := by
  rw [IndepFun_iff_Indep]
  change Indep
    ((inferInstance : MeasurableSpace (S → X)).comap (fun z (i : S) => z i))
    ((inferInstance : MeasurableSpace (T → X)).comap (fun z (i : T) => z i))
    (Measure.infinitePi μ)
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
  simp_rw [iSup_subtype]
  apply indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) _ hST
  exact (iIndepFun_iff_iIndep (fun _ : ι => inferInstance)
    (fun i z => z i) (Measure.infinitePi μ)).mp
    (iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop))

/-- In particular, a finite head and its full complementary tail are independent. -/
theorem independent_product_head_tail {ι X : Type*} [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) :
    IndepFun S.restrict (Set.compl (S : Set ι)).domRestrict
      (Measure.infinitePi μ) := by
  exact independent_product_restrictions μ (S : Set ι) (S : Set ι)ᶜ disjoint_compl_right

/-- Law of a nonzero weighted finite head of an infinite Gaussian sample. -/
theorem weighted_gaussian_head_law {ι : Type*} (S : Finset ι)
    (v : ℝ≥0) (w : S → ℂ) :
    (Measure.infinitePi (fun _ : ι => complexGaussian v)).map
      (fun z : ι → ℂ => fun i : S => w i * z i) =
    (Measure.pi (fun _ : S => complexGaussian v)).map
      (fun z : S → ℂ => fun i => w i * z i) := by
  calc
    _ = ((Measure.infinitePi (fun _ : ι => complexGaussian v)).map S.restrict).map
        (fun z : S → ℂ => fun i => w i * z i) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by rw [Measure.infinitePi_map_restrict]

/-- Positive probability of every prescribed open finite-head neighborhood. -/
theorem weighted_gaussian_head_open_pos {ι : Type*} (S : Finset ι)
    {v : ℝ≥0} (hv : v ≠ 0) (w : S → ℂ) (hw : ∀ i, w i ≠ 0)
    (U : Set (S → ℂ)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < Measure.infinitePi (fun _ : ι => complexGaussian v)
      ((fun z : ι → ℂ => fun i : S => w i * z i) ⁻¹' U) := by
  have hpos : 0 < ((Measure.pi (fun _ : S => complexGaussian v)).map
      (fun z : S → ℂ => fun i => w i * z i)) U := by
    let := weighted_finite_complexGaussian_isOpenPosMeasure hv w hw
    exact hU.measure_pos _ hne
  rw [← weighted_gaussian_head_law S v w, Measure.map_apply (by fun_prop) hU.measurableSet] at hpos
  exact hpos

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Supporting probability lemmas for stable defocusing NLS blowup

These lemmas formalize the measure and quantifier steps in the proof of
Corollary 1.2 of *Stable self-similar blowup for a supercritical defocusing
Schrödinger equation on the torus* (September 2026).
The independent head/tail argument uses Mathlib's
measure-theoretic independence theorem.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DefocusingNLS

/-- If the expectation of a nonnegative random variable is below a threshold,
its strict sublevel set has positive probability. Applied to the squared tail
norm, this supplies the tail event in the Fourier support argument. -/
theorem positive_sublevel_of_lintegral_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hmean : (∫⁻ ω, F ω ∂μ) < c) : 0 < μ {ω | F ω < c} := by
  by_contra hpos
  have hzero : μ {ω | F ω < c} = 0 := le_antisymm (le_of_not_gt hpos) bot_le
  have hbound : ∀ᵐ ω ∂μ, c ≤ F ω := by
    rw [ae_iff]
    simpa only [not_le] using hzero
  have : c ≤ ∫⁻ ω, F ω ∂μ := by
    calc
      c = ∫⁻ _ω : Ω, c ∂μ := by simp
      _ ≤ ∫⁻ ω, F ω ∂μ := lintegral_mono_ae hbound
  exact (not_le_of_gt hmean) this

section Probability

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {X H : Ω → E} {f g : E} {r : ℝ}

end Probability

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Small balls for square-summable Gaussian coefficients

The random tail has arbitrarily small expected energy; a finite head can be
placed near any prescribed target independently of that tail. The argument
proves the coefficient-space probability estimate used for Hilbert support.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DefocusingNLS

section CountableProduct

variable {ι : Type*} [Countable ι]

/-- Energy beyond a finite set of Fourier frequencies. -/
noncomputable def gaussianTailEnergy (w : ι → ℝ) (S : Finset ι) (g : ι → ℂ) : ℝ≥0∞ :=
  ∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (w i) * ENNReal.ofReal (Complex.normSq (g i))

/-- The mean tail energy is exactly the sum of the tail variances. -/
theorem gaussianTailEnergy_mean (w : ι → ℝ) (S : Finset ι) :
    (∫⁻ g, gaussianTailEnergy w S g
      ∂Measure.infinitePi (fun _ : ι => complexGaussian (1 / 2))) =
    ∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (w i) := by
  unfold gaussianTailEnergy
  have hm : ∀ i : ↥((S : Set ι)ᶜ),
      Measurable (fun g : ι → ℂ =>
        ENNReal.ofReal (w i) * ENNReal.ofReal (Complex.normSq (g i))) := by
    intro i
    fun_prop
  rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  rw [lintegral_const_mul _ (by fun_prop)]
  have hcoord : (∫⁻ g : ι → ℂ, ENNReal.ofReal (Complex.normSq (g i))
      ∂Measure.infinitePi (fun _ : ι => complexGaussian (1 / 2))) = 1 := by
    rw [← lintegral_map (f := fun z : ℂ => ENNReal.ofReal (Complex.normSq z))
      (g := fun g : ι → ℂ => g i) (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval]
    exact standard_complex_gaussian_normSq_moment
  rw [hcoord, mul_one]

/-- A small expected tail produces a positive-probability small-tail event. -/
theorem gaussianTailEnergy_small_pos (w : ι → ℝ) (S : Finset ι) {c : ℝ≥0∞}
    (hmean : (∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (w i)) < c) :
    0 < Measure.infinitePi (fun _ : ι => complexGaussian (1 / 2))
      {g | gaussianTailEnergy w S g < c} := by
  apply positive_sublevel_of_lintegral_lt
  rwa [gaussianTailEnergy_mean]

omit [Countable ι] in
/-- One finite set makes both a summable variance tail and a square-summable
fixed target tail small. -/
theorem exists_small_variance_target_tails (w : ι → ℝ) (hw : Summable w)
    (f : ι → ℂ) (hf : Summable (fun i => ‖f i‖ ^ 2)) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ S : Finset ι,
      (∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (w i)) < c ∧
      (∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (‖f i‖ ^ 2)) < c := by
  have hwlim := ENNReal.tendsto_tsum_compl_atTop_zero hw.tsum_ofReal_ne_top
  have hflim := ENNReal.tendsto_tsum_compl_atTop_zero hf.tsum_ofReal_ne_top
  exact ((hwlim.eventually (gt_mem_nhds hc)).and
    (hflim.eventually (gt_mem_nhds hc))).exists

/-- A finite prescribed coefficient error and a small infinite-tail energy
occur together with positive probability. -/
theorem gaussian_head_and_tail_pos (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : Finset ι) (f : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) {c : ℝ≥0∞}
    (hmean : (∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (w i)) < c) :
    0 < Measure.infinitePi (fun _ : ι => complexGaussian (1 / 2))
      ({g | (∑ i : S, ‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2) < δ} ∩
        {g | gaussianTailEnergy w S g < c}) := by
  classical
  let A : Set (S → ℂ) :=
    {z | (∑ i : S, ‖(Real.sqrt (w i) : ℂ) * z i - f i‖ ^ 2) < δ}
  let B : Set (↥((S : Set ι)ᶜ) → ℂ) :=
    {z | (∑' i : ↥((S : Set ι)ᶜ),
      ENNReal.ofReal (w i) * ENNReal.ofReal (Complex.normSq (z i))) < c}
  have hmA : MeasurableSet A := by
    apply measurableSet_lt <;> fun_prop
  have hmB : MeasurableSet B := by
    apply measurableSet_lt
    · apply Measurable.tsum
      intro i
      fun_prop
    · exact measurable_const
  have hindep : IndepSet
      {g | (∑ i : S, ‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2) < δ}
      {g | gaussianTailEnergy w S g < c}
      (Measure.infinitePi (fun _ : ι => complexGaussian (1 / 2))) := by
    exact (indepFun_iff_indepSet_preimage (by fun_prop) (by fun_prop)).mp
      (independent_product_head_tail (fun _ : ι => complexGaussian (1 / 2)) S)
      A B hmA hmB
  rw [hindep.measure_inter_eq_mul]
  apply ENNReal.mul_pos
  · have hpos := weighted_gaussian_head_open_pos S (v := 1 / 2) (by norm_num)
      (fun i => (Real.sqrt (w i) : ℂ))
      (fun i => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw i)).ne')
      {z : S → ℂ | (∑ i : S, ‖z i - f i‖ ^ 2) < δ}
      (by apply isOpen_lt <;> fun_prop) ⟨fun i => f i, by simpa using hδ⟩
    exact hpos.ne'
  · exact (gaussianTailEnergy_small_pos w S hmean).ne'

end CountableProduct

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

/-!
# Full support of the Fourier Gaussian law

The small-tail/independent-head estimate is converted to positive mass of
all Hilbert balls, and hence all nonempty open Sobolev sets.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DefocusingNLS

lemma ofReal_norm_sub_sq_le (x y : ℂ) :
    ENNReal.ofReal (‖x - y‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
  have h : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have ht := norm_sub_le x y
    have hp := sq_nonneg (‖x‖ - ‖y‖)
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]
  calc
    _ ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num

lemma sqrt_weight_norm_sq (w : ℝ) (hw : 0 ≤ w) (z : ℂ) :
    ‖(Real.sqrt w : ℂ) * z‖ ^ 2 = w * Complex.normSq z := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg w), Real.sq_sqrt hw, Complex.sq_norm]

section CountableProduct

variable {ι : Type*} [Countable ι]

/-- All squared-error balls about square-summable coefficient vectors have
positive probability under a positive square-summable Gaussian weighting. -/
theorem gaussian_error_energy_pos (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hwsum : Summable w) (f : ι → ℂ) (hfsum : Summable (fun i => ‖f i‖ ^ 2))
    {r : ℝ} (hr : 0 < r) :
    0 < Measure.infinitePi (fun _ : ι => complexGaussian (1 / 2))
      {g | (∑' i, ENNReal.ofReal (‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2)) <
        ENNReal.ofReal r} := by
  classical
  have hsmall : 0 < ENNReal.ofReal (r / 8) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨S, hwS, hfS⟩ := exists_small_variance_target_tails w hwsum f hfsum hsmall
  have hpos := gaussian_head_and_tail_pos w hw S f (δ := r / 2) (by positivity) hwS
  refine lt_of_lt_of_le hpos (measure_mono ?_)
  intro g hg
  change (∑' i, ENNReal.ofReal (‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2)) <
    ENNReal.ofReal r
  have hhead : (∑ i ∈ S,
      ENNReal.ofReal (‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2)) <
      ENNReal.ofReal (r / 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intro i hi; positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hh := hg.1
    change (∑ i : S, ‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2) < r / 2 at hh
    rw [Finset.sum_coe_sort S (fun i : ι => ‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2)] at hh
    exact hh
  have htail : (∑' i : ↥((S : Set ι)ᶜ),
      ENNReal.ofReal (‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2)) ≤
      2 * gaussianTailEnergy w S g +
        2 * (∑' i : ↥((S : Set ι)ᶜ), ENNReal.ofReal (‖f i‖ ^ 2)) := by
    calc
      _ ≤ ∑' i : ↥((S : Set ι)ᶜ),
          (2 * (ENNReal.ofReal (w i) * ENNReal.ofReal (Complex.normSq (g i))) +
            2 * ENNReal.ofReal (‖f i‖ ^ 2)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        simpa only [sqrt_weight_norm_sq _ (hw i).le,
          ENNReal.ofReal_mul (hw i).le] using
          ofReal_norm_sub_sq_le ((Real.sqrt (w i) : ℂ) * g i) (f i)
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; rfl
  have hstrict : (∑' i, ENNReal.ofReal (‖(Real.sqrt (w i) : ℂ) * g i - f i‖ ^ 2)) <
      ENNReal.ofReal (r / 2) +
        (2 * ENNReal.ofReal (r / 8) + 2 * ENNReal.ofReal (r / 8)) := by
    rw [← ENNReal.sum_add_tsum_compl S]
    refine lt_of_le_of_lt (add_le_add le_rfl htail) ?_
    exact ENNReal.add_lt_add hhead (ENNReal.add_lt_add
      (ENNReal.mul_lt_mul_right (by norm_num) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hg.2)
      (ENNReal.mul_lt_mul_right (by norm_num) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hfS))
  have hscale : (2 : ℝ≥0∞) * ENNReal.ofReal (r / 8) = ENNReal.ofReal (r / 4) := by
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [← htwo, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hscale, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hstrict
  simpa only [show r / 2 + (r / 4 + r / 4) = r by ring] using hstrict

end CountableProduct

/-- Every Hilbert ball has positive probability for the Gaussian Fourier law at
exactly the manuscript's Sobolev threshold. -/
theorem weightedGaussianLaw_ball_pos (k α : ℝ) (hα : k + 6 < α)
    (f : FourierL2) {r : ℝ} (hr : 0 < r) :
    0 < weightedGaussianLaw k α (Metric.ball f r) := by
  have hw : ∀ n, 0 < sobolevVariance k α n := by
    intro n
    exact Real.rpow_pos_of_pos (by positivity) _
  have hf : Summable (fun n => ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) f).summable
  have hpos := gaussian_error_energy_pos (sobolevVariance k α) hw
    (summable_sobolev_variances k α hα) (fun n => f n) hf (sq_pos_of_pos hr)
  change 0 < fourierGaussianLaw _ at hpos
  rw [weightedGaussianLaw, Measure.map_apply (measurable_weightedGaussianVector k α)
    Metric.isOpen_ball.measurableSet]
  refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
  filter_upwards [ae_weightedGaussianVector_coefficients k α hα] with g hg herror
  change dist (weightedGaussianVector k α g) f < r
  rw [dist_eq_norm]
  have hnorm : ENNReal.ofReal (‖weightedGaussianVector k α g - f‖ ^ 2) =
      ∑' n, ENNReal.ofReal
        (‖(Real.sqrt (sobolevVariance k α n) : ℂ) * g n - f n‖ ^ 2) := by
    have hs : Summable (fun n => ‖(weightedGaussianVector k α g - f) n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.hasSum_norm (p := 2) (by norm_num) (weightedGaussianVector k α g - f)).summable
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (weightedGaussianVector k α g - f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    rw [hn, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hs]
    congr 1
    funext n
    simp only [lp.coeFn_sub, Pi.sub_apply, hg n, weightedGaussianCoefficient]
    rfl
  change (∑' n, ENNReal.ofReal
      (‖(Real.sqrt (sobolevVariance k α n) : ℂ) * g n - f n‖ ^ 2) < ENNReal.ofReal (r ^ 2)) at herror
  rw [← hnorm] at herror
  have hsq := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr)).mp herror
  nlinarith [norm_nonneg (weightedGaussianVector k α g - f)]

/-- The Fourier Gaussian law has full support in its Sobolev Hilbert model. -/
theorem weightedGaussianLaw_isOpenPosMeasure (k α : ℝ) (hα : k + 6 < α) :
    (weightedGaussianLaw k α).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨f, hf⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU f hf
  exact (lt_of_lt_of_le (weightedGaussianLaw_ball_pos k α hα f hr)
    (measure_mono hball)).ne'

end DefocusingNLS

end OAI
end
end

section
section
namespace OAI

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

theorem gaussian_blowup_oai (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧
      (∀ f ∈ U, IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f) ∧
      ∀ α : ℝ, (k : ℝ) + 6 < α →
        (∀ᵐ g ∂fourierGaussianLaw, Memℓp (weightedGaussianCoefficient k α g) 2) ∧
        (∀ᵐ g ∂fourierGaussianLaw, ∀ n,
          sobolevFourierCoefficient k (weightedGaussianVector k α g) n =
            (1 + ‖n‖ ^ 2) ^ (-α / 2) • g n) ∧
        0 < weightedGaussianLaw k α U := by
  obtain ⟨p, k, hp, hodd, hp3, hk, U, hUn, hUo, hU⟩ := OAI.DefocusingNLS.stable_blowup p₀
  refine ⟨p, k, hp, hodd, hp3, hk, U, hUn, hUo, hU, ?_⟩
  intro α hα
  let : (weightedGaussianLaw k α).IsOpenPosMeasure := weightedGaussianLaw_isOpenPosMeasure k α hα
  exact ⟨ae_mem_l2_gaussian_coefficients k α hα, ae_sobolevFourierCoefficient k α hα,
    hUo.measure_pos _ hUn⟩

end DefocusingNLS

end OAI
end
end

theorem solution : type_of% @OAI.DefocusingNLS.gaussian_blowup_oai := @OAI.DefocusingNLS.gaussian_blowup_oai
