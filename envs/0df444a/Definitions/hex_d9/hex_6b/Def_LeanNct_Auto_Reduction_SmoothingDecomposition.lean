-- Prove2me | Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
-- name    : LeanNct_Auto_Reduction_SmoothingDecomposition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:36:15.207473+00:00
-- url     : https://prove2.me/theorems/d96bc3bb-2a1c-5b93-a1b9-b1a7d97f20a9
-- title:
--   Smoothing Decomposition
-- statement:
--   Definitions and structural lemmas for Smoothing Decomposition, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
noncomputable def aux_realRescaled (t : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ t⁻¹ * f (t⁻¹ * x)
noncomputable def aux_realConvolution (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ ∫ y : ℝ, f y * g (x - y)
noncomputable def aux_indicator (s : Set ℝ) : ℝ → ℝ :=
  s.indicator (fun _ : ℝ ↦ 1)
def aux_frequencyAnnulus : Set ℝ :=
  Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1
abbrev aux_sd_annulusOne (r R : ℝ) : Set ℝ :=
  Auto.aux_annulusOne r R
noncomputable def aux_sd_T (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ deriv (fun y ↦ y * f y) x
def aux_uniformlyConverges (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ, |f n x - g x| < ε
def aux_convergesInL2 (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  Tendsto (fun N ↦ eLpNorm (fun x ↦ f N x - g x) 2 volume) atTop (nhds 0)
noncomputable def aux_integerIntervalSum (f : ℤ → ℝ → ℝ) (a b : ℤ) : ℝ → ℝ :=
  fun x ↦ ∑ j ∈ Finset.Icc a b, f j x
structure windowBasedBumpFunctions where
  phi0 : SchwartzMap ℝ ℝ
  phi1 : SchwartzMap ℝ ℝ
  universalPair : uniPair phi0 phi1
namespace windowBasedBumpFunctions
noncomputable def theta (b : windowBasedBumpFunctions) : ℝ → ℝ :=
  fun x ↦ b.phi0 x - aux_realRescaled 2 (fun y ↦ b.phi0 y) x
noncomputable def thetaTilde (b : windowBasedBumpFunctions) : ℝ → ℝ :=
  aux_realConvolution (aux_indicator (Set.Ici 0)) (theta b)
noncomputable def phiZero (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℝ :=
  aux_realConvolution
    (fun x ↦
      aux_realConvolution (aux_indicator (Set.Ico 0 1)) (fun y ↦ b.phi0 y) x - b.phi0 x)
    (aux_realRescaled ((2 : ℝ) ^ k) (theta b))
noncomputable def phiOne (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℝ :=
  aux_realConvolution (aux_indicator (Set.Ici 0))
    (aux_realRescaled ((2 : ℝ) ^ k) (theta b))
noncomputable def phiTwo (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℝ :=
  fun x ↦ -aux_realConvolution (aux_indicator (Set.Ici 1))
    (aux_realRescaled ((2 : ℝ) ^ k) (theta b)) x
noncomputable def phiThree (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℝ :=
  fun x ↦ ((2 : ℝ) ^ k) *
    aux_realRescaled ((2 : ℝ) ^ (-k)) (phiZero b k) x
noncomputable def phiFour (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℝ :=
  fun u ↦ ((2 : ℝ) ^ k) * thetaTilde b (u - (2 : ℝ) ^ (-k))
noncomputable def smoothingPartialSum (b : windowBasedBumpFunctions) (N : ℕ) : ℝ → ℝ :=
  fun x ↦
    b.phi0 x +
      aux_integerIntervalSum (phiZero b) (-2) (N : ℤ) x +
      aux_integerIntervalSum (fun k ↦ fun y ↦ phiOne b k y + phiTwo b k y)
        (-(N : ℤ)) (-1) x
end windowBasedBumpFunctions
def C_thetaDecay (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * N + 2) * C_uniPair
def C_absDerivFourierPhiThreeLe : ℕ → ℝ
  | 0 => 4
  | 1 => 28 * C_uniPair + 4
  | 2 => 96 * C_uniPair ^ 2 + 140 * C_uniPair + 86
  | 3 => 69 * (2 : ℝ) ^ 4 * C_uniPair ^ 2 + 47 * 2 * 5 ^ 2 * C_uniPair + 2 ^ 11
  | _ + 4 => 0
def C_absDerivFourierTPhiThreeLe (m : ℕ) : ℝ :=
  m * C_absDerivFourierPhiThreeLe m + C_absDerivFourierPhiThreeLe (m + 1)
def C_thetaPrimitive (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (5 * N + 6) * C_uniPair
noncomputable def aux_thetaBasic (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ f x - aux_realRescaled 2 f x
theorem aux_two_zpow_ne_zero (z : ℤ) : (2 : ℝ) ^ z ≠ 0 := by
  positivity
theorem aux_realRescaled_thetaBasic (f : ℝ → ℝ) (ell : ℤ) :
    aux_realRescaled ((2 : ℝ) ^ ell) (aux_thetaBasic f) =
      fun x ↦ aux_realRescaled ((2 : ℝ) ^ ell) f x -
        aux_realRescaled ((2 : ℝ) ^ (ell + 1)) f x := by
  funext x
  simp only [aux_thetaBasic, aux_realRescaled]
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [aux_two_zpow_ne_zero]
theorem aux_sd_sum_Ico_int_telescope {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (a : ℤ) (N : ℕ) :
    (∑ r ∈ Finset.Ico a (a + (N : ℤ)), (f r - f (r + 1))) =
      f a - f (a + (N : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ha : a ≤ a + (N : ℤ) := by omega
    rw [show a + ((N + 1 : ℕ) : ℤ) = (a + (N : ℤ)) + 1 by omega]
    rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one ha]
    rw [ih]
    abel
theorem aux_sum_Icc_int_telescope {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (a : ℤ) (N : ℕ) :
    (∑ r ∈ Finset.Icc a (a + (N : ℤ)), (f r - f (r + 1))) =
      f a - f (a + (N : ℤ) + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  have h := aux_sd_sum_Ico_int_telescope f a (N + 1)
  convert h using 1 <;> push_cast <;> ring_nf
theorem aux_bumpBasic_partial_sum_eq (f : ℝ → ℝ) (m : ℤ) (N : ℕ) :
    aux_integerIntervalSum
      (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell) (aux_thetaBasic f))
      m (m + (N : ℤ)) =
      fun x ↦ aux_realRescaled ((2 : ℝ) ^ m) f x -
        aux_realRescaled ((2 : ℝ) ^ (m + (N : ℤ) + 1)) f x := by
  funext x
  unfold aux_integerIntervalSum
  simp_rw [aux_realRescaled_thetaBasic]
  exact aux_sum_Icc_int_telescope
    (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell) f x) m N
theorem aux_bumpBasic_rescale_abs_le (f : ℝ → ℝ) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) (t x : ℝ) (ht : 0 < t) :
    |aux_realRescaled t f x| ≤ C * t⁻¹ := by
  unfold aux_realRescaled
  rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
  calc
    t⁻¹ * |f (t⁻¹ * x)| ≤ t⁻¹ * C :=
      mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr ht.le)
    _ = C * t⁻¹ := mul_comm _ _
theorem aux_bumpBasic_zpow_tail_factor (C : ℝ) (m : ℤ) (n : ℕ) :
    C * ((2 : ℝ) ^ (m + (n : ℤ) + 1))⁻¹ =
      (C * ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ n) := by
  rw [show m + (n : ℤ) + 1 = m + ((n : ℤ) + 1) by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) m ((n : ℤ) + 1),
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (n : ℤ) 1,
    zpow_natCast, div_pow]
  field_simp [aux_two_zpow_ne_zero]
  ring
theorem aux_bumpBasic_uniform_partial_sum (f : ℝ → ℝ) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) (m : ℤ) :
    aux_uniformlyConverges
      (fun N ↦ aux_integerIntervalSum
        (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell) (aux_thetaBasic f))
        m (m + (N : ℤ)))
      (aux_realRescaled ((2 : ℝ) ^ m) f) := by
  intro ε hε
  let A : ℝ := C * ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ)⁻¹
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => A * (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    by simpa using hpow.const_mul A
  have hevent : ∀ᶠ n : ℕ in atTop, A * (1 / 2 : ℝ) ^ n ∈ Metric.ball 0 ε :=
    hlim.eventually (Metric.ball_mem_nhds _ hε)
  rcases (eventually_atTop.1 hevent) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn x
  have hsmall : |A * (1 / 2 : ℝ) ^ n| < ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using hN n hn
  have hscale : 0 < (2 : ℝ) ^ (m + (n : ℤ) + 1) :=
    zpow_pos (by norm_num) _
  have hcoef : C * ((2 : ℝ) ^ (m + (n : ℤ) + 1))⁻¹ < ε := by
    rw [aux_bumpBasic_zpow_tail_factor]
    exact (le_abs_self _).trans_lt (by simpa [A] using hsmall)
  change |aux_integerIntervalSum
    (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell) (aux_thetaBasic f))
    m (m + (n : ℤ)) x - aux_realRescaled ((2 : ℝ) ^ m) f x| < ε
  rw [aux_bumpBasic_partial_sum_eq]
  have hdiff :
      (aux_realRescaled ((2 : ℝ) ^ m) f x -
        aux_realRescaled ((2 : ℝ) ^ (m + (n : ℤ) + 1)) f x) -
          aux_realRescaled ((2 : ℝ) ^ m) f x =
        -aux_realRescaled ((2 : ℝ) ^ (m + (n : ℤ) + 1)) f x := by
    ring
  rw [hdiff, abs_neg]
  exact (aux_bumpBasic_rescale_abs_le f C hC _ x hscale).trans_lt hcoef
theorem aux_bumpBasic_rescale_integrable (f : SchwartzMap ℝ ℝ) (t : ℝ)
    (ht : 0 < t) :
    Integrable (aux_realRescaled t (fun x ↦ f x)) := by
  unfold aux_realRescaled
  convert (f.integrable.comp_mul_left' (inv_ne_zero ht.ne')).const_mul t⁻¹ using 1
theorem aux_bumpBasic_fourier_sub_of_integrable (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (g x : ℂ)) xi := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ x, ‖e x‖ ≤ (1 : ℝ) := by
    intro x
    rw [show e x = Complex.exp (((-2 * Real.pi * x * xi : ℝ) : ℂ) * Complex.I) by rfl,
      Complex.norm_exp]
    norm_num
  have hf' : Integrable (fun x : ℝ ↦ e x * (f x : ℂ)) :=
    hf.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  have hg' : Integrable (fun x : ℝ ↦ e x * (g x : ℂ)) :=
    hg.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, e x * ((f x - g x : ℝ) : ℂ)) = _
  calc
    (∫ x : ℝ, e x * ((f x - g x : ℝ) : ℂ)) =
      ∫ x : ℝ, (e x * (f x : ℂ) - e x * (g x : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        push_cast
        ring
    _ = (∫ x : ℝ, e x * (f x : ℂ)) - ∫ x : ℝ, e x * (g x : ℂ) :=
      integral_sub hf' hg'
    _ = _ := by rfl
theorem aux_bumpBasic_rescale_fourier (t : ℝ) (ht : 0 < t)
    (f : ℝ → ℝ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_realRescaled t f x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (t * xi) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let g : ℝ → ℂ := fun q => (f q : ℂ) *
    Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * (q : ℂ) * ((t * xi : ℝ) : ℂ)))
  calc
    (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I) •
        (aux_realRescaled t f x : ℂ)) = ∫ x : ℝ, (t⁻¹ : ℂ) * g (t⁻¹ * x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [g, aux_realRescaled]
      have hphase : Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I) =
          Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * ((t⁻¹ * x : ℝ) : ℂ) *
            ((t * xi : ℝ) : ℂ))) := by
        congr 1
        push_cast
        field_simp [ne_of_gt ht]
      rw [hphase]
      push_cast
      ring
    _ = (t⁻¹ : ℂ) * ∫ x : ℝ, g (t⁻¹ * x) := by rw [integral_const_mul]
    _ = (t⁻¹ : ℂ) * (|t| • ∫ y : ℝ, g y) := by
      rw [Measure.integral_comp_inv_mul_left]
    _ = ∫ y : ℝ, g y := by
      rw [abs_of_pos ht]
      field_simp [ne_of_gt ht]
      rw [Complex.real_smul]
    _ = ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * (t * xi)) * Complex.I) •
        (f x : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [g]
      push_cast
      ring_nf
theorem aux_bumpBasic_fourier_theta (f : SchwartzMap ℝ ℝ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ (aux_thetaBasic (fun y ↦ f y) x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) (2 * xi) := by
  rw [show (fun x : ℝ ↦ (aux_thetaBasic (fun y ↦ f y) x : ℂ)) =
      (fun x : ℝ ↦ (((fun y ↦ f y) x -
        aux_realRescaled 2 (fun y ↦ f y) x : ℝ) : ℂ)) by rfl,
    aux_bumpBasic_fourier_sub_of_integrable _ _ f.integrable
      (aux_bumpBasic_rescale_integrable f 2 (by norm_num)),
    aux_bumpBasic_rescale_fourier 2 (by norm_num)]
theorem aux_bumpBasic_fourier_theta_support (f : SchwartzMap ℝ ℝ)
    (hsupp : Function.support (FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) 1)
    (hone : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi = 1) :
    Function.support (FourierTransform.fourier (fun x : ℝ ↦
      (aux_thetaBasic (fun y ↦ f y) x : ℂ))) ⊆ aux_frequencyAnnulus := by
  intro xi hxi
  by_contra hxann
  apply (Function.mem_support.mp hxi)
  rw [aux_bumpBasic_fourier_theta]
  have hzero (u : ℝ) (hu : u ∉ Set.Icc (-1 : ℝ) 1) :
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) u = 0 := by
    by_cases hz : FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) u = 0
    · exact hz
    exfalso
    exact hu (hsupp (Function.mem_support.mpr hz))
  by_cases hleft : -(1 / 4 : ℝ) < xi
  · by_cases hright : xi < 1 / 4
    · rw [hone xi ⟨by linarith, by linarith⟩,
        hone (2 * xi) ⟨by linarith, by linarith⟩]
      norm_num
    · have htail : 1 < xi := by
        by_contra h
        apply hxann
        exact Or.inr ⟨le_of_not_gt hright, le_of_not_gt h⟩
      rw [hzero xi (by rintro ⟨_, hupper⟩; linarith),
        hzero (2 * xi) (by rintro ⟨_, hupper⟩; linarith)]
      ring
  · have htail : xi < -1 := by
      by_contra h
      apply hxann
      exact Or.inl ⟨le_of_not_gt h, le_of_not_gt hleft⟩
    rw [hzero xi (by rintro ⟨hlower, _⟩; linarith),
      hzero (2 * xi) (by rintro ⟨hlower, _⟩; linarith)]
    ring
theorem bumpBasic (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ))) ⊆ aux_frequencyAnnulus ∧
    ∀ m : ℤ,
      aux_uniformlyConverges
        (fun N ↦ aux_integerIntervalSum
          (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell)
            (windowBasedBumpFunctions.theta b)) m (m + (N : ℤ)))
        (aux_realRescaled ((2 : ℝ) ^ m) (fun x ↦ b.phi0 x)) := by
  have hwindow : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  have hsupp := hwindow.2.2.1
  have hone := hwindow.2.2.2.1
  have htheta : windowBasedBumpFunctions.theta b =
      aux_thetaBasic (fun x ↦ b.phi0 x) := by
    rfl
  constructor
  · rw [htheta]
    exact aux_bumpBasic_fourier_theta_support b.phi0 hsupp hone
  · intro m
    rw [htheta]
    apply aux_bumpBasic_uniform_partial_sum (fun x ↦ b.phi0 x)
      (SchwartzMap.seminorm ℝ 0 0 b.phi0)
    intro x
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ b.phi0 x
theorem aux_smoothing_realConvolution_complex (f g : ℝ → ℝ) (x : ℝ) :
    (aux_realConvolution f g x : ℂ) =
      ((fun y : ℝ => (f y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun y : ℝ => (g y : ℂ))) x := by
  unfold aux_realConvolution
  exact (integral_ofReal (𝕜 := ℂ)
    (f := fun y : ℝ => f y * g (x - y))).symm.trans (by
      apply integral_congr_ae
      filter_upwards [] with y
      push_cast
      rfl)
theorem aux_smoothing_indicator_Ico_integrable :
    Integrable (aux_indicator (Set.Ico (0 : ℝ) 1)) := by
  rw [show aux_indicator (Set.Ico (0 : ℝ) 1) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ : ℝ => 1) by rfl,
    MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ico_subset_Icc_self
noncomputable def aux_smoothing_R (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℝ :=
  aux_realRescaled ((2 : ℝ) ^ k) (fun y ↦ b.phi0 y)
noncomputable def aux_smoothing_G (b : windowBasedBumpFunctions) : ℝ → ℝ :=
  fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
    (fun y ↦ b.phi0 y) x - b.phi0 x
theorem aux_smoothing_fourier_real_const_mul (c : ℝ) (f : ℝ → ℝ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => ((c * f x : ℝ) : ℂ)) xi =
      (c : ℂ) * FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  push_cast
  ring
theorem fourierPhiThreeEq (b : windowBasedBumpFunctions) (k : ℤ) (ξ : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) ξ =
      (↑((2 : ℝ) ^ k) : ℂ) *
        (FourierTransform.fourier
          (fun x : ℝ ↦ (aux_indicator (Set.Ico 0 1) x : ℂ))
          ((2 : ℝ) ^ (-k) * ξ) - 1) *
        FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ))
          ((2 : ℝ) ^ (-k) * ξ) *
        FourierTransform.fourier
          (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) ξ := by
  let I : ℝ → ℝ := aux_indicator (Set.Ico 0 1)
  let K : ℝ → ℝ := fun x => b.phi0 x
  let T : ℝ → ℝ := windowBasedBumpFunctions.theta b
  let A : ℝ := (2 : ℝ) ^ k
  let B : ℝ := (2 : ℝ) ^ (-k)
  let G : ℝ → ℝ := fun x => aux_realConvolution I K x - K x
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hI : Integrable I := by
    simpa [I] using aux_smoothing_indicator_Ico_integrable
  have hK : Integrable K := by simpa [K] using b.phi0.integrable
  have hT : Integrable T := by
    change Integrable (fun x => b.phi0 x - aux_realRescaled 2 (fun y => b.phi0 y) x)
    exact b.phi0.integrable.sub
      (aux_bumpBasic_rescale_integrable b.phi0 2 (by norm_num))
  have hBT : Integrable (aux_realRescaled A T) := by
    unfold aux_realRescaled
    convert (hT.comp_mul_left' (inv_ne_zero hA.ne')).const_mul A⁻¹ using 1
  have hIK : Integrable (aux_realConvolution I K) :=
    hI.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK
  have hG : Integrable G := hIK.sub hK
  have hscale : A * (B * ξ) = ξ := by
    dsimp [A, B]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  change FourierTransform.fourier (fun x : ℝ =>
      ((A * aux_realRescaled B (aux_realConvolution G (aux_realRescaled A T)) x : ℝ) : ℂ)) ξ = _
  rw [aux_smoothing_fourier_real_const_mul A _ ξ,
    aux_bumpBasic_rescale_fourier B hB]
  rw [show (fun x : ℝ => (aux_realConvolution G (aux_realRescaled A T) x : ℂ)) =
      ((fun x : ℝ => (G x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ => (aux_realRescaled A T x : ℂ))) by
        funext x
        exact aux_smoothing_realConvolution_complex G (aux_realRescaled A T) x,
    Real.fourier_mul_convolution_eq (R := ℂ)
      (f₁ := fun x : ℝ => (G x : ℂ))
      (f₂ := fun x : ℝ => (aux_realRescaled A T x : ℂ)) hG.ofReal hBT.ofReal,
    aux_bumpBasic_rescale_fourier A hA]
  rw [hscale]
  have hGform : FourierTransform.fourier (fun x : ℝ => (G x : ℂ)) (B * ξ) =
      (FourierTransform.fourier (fun x : ℝ => (I x : ℂ)) (B * ξ) - 1) *
        FourierTransform.fourier (fun x : ℝ => (K x : ℂ)) (B * ξ) := by
    rw [show (fun x : ℝ => (G x : ℂ)) =
      fun x : ℝ => ((aux_realConvolution I K x - K x : ℝ) : ℂ) by rfl,
      aux_bumpBasic_fourier_sub_of_integrable _ _ hIK hK]
    rw [show (fun x : ℝ => (aux_realConvolution I K x : ℂ)) =
      ((fun x : ℝ => (I x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ => (K x : ℂ))) by
          funext x
          exact aux_smoothing_realConvolution_complex I K x,
      Real.fourier_mul_convolution_eq (R := ℂ)
        (f₁ := fun x : ℝ => (I x : ℂ)) (f₂ := fun x : ℝ => (K x : ℂ))
        hI.ofReal hK.ofReal]
    ring
  rw [hGform]
  simp only [I, K, T, A, B]
  ring
namespace aux_phiThree
def icoC : ℝ → ℂ := fun x => (aux_indicator (Set.Ico 0 1) x : ℂ)
def factorA (k : ℤ) : ℝ → ℂ := fun x =>
  (↑((2 : ℝ) ^ k) : ℂ) *
    (FourierTransform.fourier icoC ((2 : ℝ) ^ (-k) * x) - 1)
end aux_phiThree
namespace aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
def F (b : windowBasedBumpFunctions) : ℝ → ℂ :=
  FourierTransform.fourier (fun x : ℝ => (b.phi0 x : ℂ))
def B (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℂ :=
  fun x => F b ((2 : ℝ) ^ (-k) * x)
def C (b : windowBasedBumpFunctions) : ℝ → ℂ :=
  FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ))
end
end aux_phiThreeBC
namespace aux_phiThreeProduct
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
def D (c : ℝ) : ℕ → ℝ
  | 0 => 4
  | 1 => 28 * c + 4
  | 2 => 96 * c ^ 2 + 140 * c + 86
  | 3 => 69 * (2 : ℝ) ^ 4 * c ^ 2 + 47 * 2 * 5 ^ 2 * c + 2 ^ 11
  | _ + 4 => 0
end
end aux_phiThreeProduct
namespace aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
def F (b : windowBasedBumpFunctions) : ℝ → ℂ :=
  FourierTransform.fourier (fun x : ℝ => (b.phi0 x : ℂ))
def B (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℂ :=
  fun x => F b ((2 : ℝ) ^ (-k) * x)
def C (b : windowBasedBumpFunctions) : ℝ → ℂ :=
  FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ))
end
end aux_phiThreeSmall
theorem aux_TphiThree_indicator_Ico_integrable :
    Integrable (aux_indicator (Set.Ico (0 : ℝ) 1)) := by
  rw [show aux_indicator (Set.Ico (0 : ℝ) 1) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ : ℝ ↦ 1) by rfl,
    MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
    Ico_subset_Icc_self
theorem aux_TphiThree_indicator_fourier_contDiff :
    ContDiff ℝ (⊤ : ℕ∞)
      (FourierTransform.fourier
        (fun x : ℝ ↦ (aux_indicator (Set.Ico (0 : ℝ) 1) x : ℂ))) := by
  apply Real.contDiff_fourier
  intro n hn
  have hI_meas : Measurable (aux_indicator (Set.Ico (0 : ℝ) 1)) := by
    unfold aux_indicator
    exact measurable_const.indicator measurableSet_Ico
  have hpow_meas : Measurable (fun x : ℝ => ‖x‖ ^ n) := by
    simpa using (measurable_id.norm.pow (measurable_const : Measurable fun _ : ℝ => n))
  apply Integrable.mono' aux_TphiThree_indicator_Ico_integrable
  · exact (hpow_meas.mul
      (Complex.ofRealCLM.continuous.measurable.comp hI_meas).norm).aestronglyMeasurable
  filter_upwards [] with x
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · simp only [Real.norm_eq_abs, aux_indicator, hx, indicator_of_mem, Complex.ofReal_one,
      norm_one, mul_one, norm_pow, abs_abs]
    have hxabs : |x| ≤ 1 := by
      rw [abs_of_nonneg hx.1]
      exact hx.2.le
    have hpow : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hxabs
    simpa [Real.norm_eq_abs] using hpow
  · simp [aux_indicator, hx]
theorem aux_TphiThree_rescale_fourier (t : ℝ) (ht : 0 < t)
    (f : ℝ → ℝ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_realRescaled t f x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (t * xi) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let g : ℝ → ℂ := fun q => (f q : ℂ) *
    Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * (q : ℂ) * ((t * xi : ℝ) : ℂ)))
  calc
    (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I) •
        (aux_realRescaled t f x : ℂ)) = ∫ x : ℝ, (t⁻¹ : ℂ) * g (t⁻¹ * x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [g, aux_realRescaled]
      have hphase : Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I) =
          Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * ((t⁻¹ * x : ℝ) : ℂ) *
            ((t * xi : ℝ) : ℂ))) := by
        congr 1
        push_cast
        field_simp [ne_of_gt ht]
      rw [hphase]
      push_cast
      ring
    _ = (t⁻¹ : ℂ) * ∫ x : ℝ, g (t⁻¹ * x) := by rw [integral_const_mul]
    _ = (t⁻¹ : ℂ) * (|t| • ∫ y : ℝ, g y) := by
      rw [Measure.integral_comp_inv_mul_left]
    _ = ∫ y : ℝ, g y := by
      rw [abs_of_pos ht]
      field_simp [ne_of_gt ht]
      rw [Complex.real_smul]
    _ = ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * (t * xi)) * Complex.I) •
        (f x : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [g]
      push_cast
      ring_nf
theorem aux_TphiThree_fourier_sub (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (g x : ℂ)) xi := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (↑(-2 * Real.pi * x * xi) * Complex.I)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ x, ‖e x‖ ≤ (1 : ℝ) := by
    intro x
    rw [show e x = Complex.exp (((-2 * Real.pi * x * xi : ℝ) : ℂ) * Complex.I) by rfl,
      Complex.norm_exp]
    norm_num
  have hf' : Integrable (fun x : ℝ ↦ e x * (f x : ℂ)) :=
    hf.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  have hg' : Integrable (fun x : ℝ ↦ e x * (g x : ℂ)) :=
    hg.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, e x * ((f x - g x : ℝ) : ℂ)) = _
  calc
    (∫ x : ℝ, e x * ((f x - g x : ℝ) : ℂ)) =
      ∫ x : ℝ, (e x * (f x : ℂ) - e x * (g x : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        push_cast
        ring
    _ = (∫ x : ℝ, e x * (f x : ℂ)) - ∫ x : ℝ, e x * (g x : ℂ) :=
      integral_sub hf' hg'
    _ = _ := by rfl
theorem aux_TphiThree_theta_fourier_eq (b : windowBasedBumpFunctions) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ)) (2 * xi) := by
  have hrescale : Integrable (aux_realRescaled 2 (fun y ↦ b.phi0 y)) := by
    unfold aux_realRescaled
    convert (b.phi0.integrable.comp_mul_left'
      (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul (2 : ℝ)⁻¹ using 1
  rw [show (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) =
      (fun x : ℝ ↦ (((fun y ↦ b.phi0 y) x -
        aux_realRescaled 2 (fun y ↦ b.phi0 y) x : ℝ) : ℂ)) by rfl,
    aux_TphiThree_fourier_sub _ _ b.phi0.integrable hrescale xi,
    aux_TphiThree_rescale_fourier 2 (by norm_num)]
theorem aux_TphiThree_phi0_fourier_contDiff (b : windowBasedBumpFunctions) :
    ContDiff ℝ (⊤ : ℕ∞)
      (FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ))) := by
  let phiC : SchwartzMap ℝ ℂ :=
    b.phi0.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hs : ContDiff ℝ (⊤ : ℕ∞) (FourierTransform.fourier phiC : ℝ → ℂ) :=
    (FourierTransform.fourier phiC).smooth (⊤ : ℕ∞)
  have hphiC : (phiC : ℝ → ℂ) = fun x : ℝ => (b.phi0 x : ℂ) := by
    funext x
    simp [phiC, SchwartzMap.postcompCLM_apply]
  rw [SchwartzMap.fourier_coe, hphiC] at hs
  exact hs
theorem aux_TphiThree_theta_fourier_contDiff (b : windowBasedBumpFunctions) :
    ContDiff ℝ (⊤ : ℕ∞)
      (FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ))) := by
  rw [show FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) =
      fun xi ↦ FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ)) (2 * xi) by
      funext xi
      exact aux_TphiThree_theta_fourier_eq b xi]
  exact (aux_TphiThree_phi0_fourier_contDiff b).sub
    ((aux_TphiThree_phi0_fourier_contDiff b).comp (by fun_prop))
theorem aux_TphiThree_phiThree_fourier_contDiff
    (b : windowBasedBumpFunctions) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (FourierTransform.fourier
        (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) := by
  rw [show FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) =
      fun xi ↦ (↑((2 : ℝ) ^ k) : ℂ) *
        (FourierTransform.fourier
          (fun x : ℝ ↦ (aux_indicator (Set.Ico 0 1) x : ℂ))
          ((2 : ℝ) ^ (-k) * xi) - 1) *
        FourierTransform.fourier (fun x : ℝ ↦ (b.phi0 x : ℂ))
          ((2 : ℝ) ^ (-k) * xi) *
        FourierTransform.fourier
          (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) xi by
      funext xi
      exact fourierPhiThreeEq b k xi]
  exact ((contDiff_const.mul
    ((aux_TphiThree_indicator_fourier_contDiff.comp (by fun_prop)).sub contDiff_const)).mul
      ((aux_TphiThree_phi0_fourier_contDiff b).comp (by fun_prop))).mul
        (aux_TphiThree_theta_fourier_contDiff b)
theorem aux_TphiThree_phiThree_fourier_support
    (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) ⊆
      aux_frequencyAnnulus := by
  intro xi hxi
  by_contra hxi_ann
  apply Function.mem_support.mp hxi
  rw [fourierPhiThreeEq]
  have htheta : FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) xi = 0 := by
    by_contra htheta
    exact hxi_ann ((bumpBasic b).1 (Function.mem_support.mpr htheta))
  rw [htheta]
  ring
theorem aux_TphiThree_phiThree_fourier_compact
    (b : windowBasedBumpFunctions) (k : ℤ) :
    HasCompactSupport (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.union isCompact_Icc)
  exact aux_TphiThree_phiThree_fourier_support b k
noncomputable def aux_TphiThree_G (b : windowBasedBumpFunctions) : ℝ → ℝ :=
  fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
    (fun y ↦ b.phi0 y) x - b.phi0 x
theorem aux_TphiThree_theta_integrable (b : windowBasedBumpFunctions) :
    Integrable (windowBasedBumpFunctions.theta b) := by
  have hrescale : Integrable (aux_realRescaled 2 (fun y ↦ b.phi0 y)) := by
    unfold aux_realRescaled
    convert (b.phi0.integrable.comp_mul_left'
      (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul (2 : ℝ)⁻¹ using 1
  change Integrable (fun x ↦ b.phi0 x - aux_realRescaled 2 (fun y ↦ b.phi0 y) x)
  exact b.phi0.integrable.sub hrescale
theorem aux_TphiThree_theta_continuous (b : windowBasedBumpFunctions) :
    Continuous (windowBasedBumpFunctions.theta b) := by
  unfold windowBasedBumpFunctions.theta aux_realRescaled
  fun_prop
theorem aux_TphiThree_rescale_integrable (f : ℝ → ℝ) (hf : Integrable f)
    (t : ℝ) (ht : t ≠ 0) :
    Integrable (aux_realRescaled t f) := by
  unfold aux_realRescaled
  convert (hf.comp_mul_left' (inv_ne_zero ht)).const_mul t⁻¹ using 1
theorem aux_TphiThree_G_integrable (b : windowBasedBumpFunctions) :
    Integrable (aux_TphiThree_G b) := by
  have hconv : Integrable (aux_realConvolution (aux_indicator (Set.Ico (0 : ℝ) 1))
      (fun y ↦ b.phi0 y)) := by
    change Integrable ((aux_indicator (Set.Ico (0 : ℝ) 1) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume] fun y ↦ b.phi0 y) : ℝ → ℝ)
    exact aux_TphiThree_indicator_Ico_integrable.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) b.phi0.integrable
  exact hconv.sub b.phi0.integrable
theorem aux_TphiThree_theta_bddAbove (b : windowBasedBumpFunctions) :
    BddAbove (Set.range fun x ↦ ‖windowBasedBumpFunctions.theta b x‖) := by
  let S : ℝ := SchwartzMap.seminorm ℝ 0 0 b.phi0
  refine ⟨(3 / 2 : ℝ) * S, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold windowBasedBumpFunctions.theta aux_realRescaled
  calc
    ‖b.phi0 x - (2 : ℝ)⁻¹ * b.phi0 ((2 : ℝ)⁻¹ * x)‖ ≤
        ‖b.phi0 x‖ + ‖(2 : ℝ)⁻¹ * b.phi0 ((2 : ℝ)⁻¹ * x)‖ := norm_sub_le _ _
    _ ≤ S + (1 / 2 : ℝ) * S := by
      rw [norm_mul, Real.norm_eq_abs]
      norm_num
      gcongr
      · simpa [S, Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ b.phi0 x
      · simpa [S, Real.norm_eq_abs] using
          SchwartzMap.norm_le_seminorm ℝ b.phi0 ((2 : ℝ)⁻¹ * x)
    _ = (3 / 2 : ℝ) * S := by ring
theorem aux_TphiThree_rescaled_theta_bddAbove
    (b : windowBasedBumpFunctions) (t : ℝ) :
    BddAbove (Set.range fun x ↦
      ‖aux_realRescaled t (windowBasedBumpFunctions.theta b) x‖) := by
  rcases aux_TphiThree_theta_bddAbove b with ⟨C, hC⟩
  refine ⟨‖t⁻¹‖ * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold aux_realRescaled
  change ‖t⁻¹ * windowBasedBumpFunctions.theta b (t⁻¹ * x)‖ ≤ ‖t⁻¹‖ * C
  rw [norm_mul]
  gcongr
  exact hC ⟨t⁻¹ * x, rfl⟩
theorem aux_TphiThree_phiZero_integrable (b : windowBasedBumpFunctions) (k : ℤ) :
    Integrable (windowBasedBumpFunctions.phiZero b k) := by
  have hA : (2 : ℝ) ^ k ≠ 0 := by positivity
  have htheta := aux_TphiThree_rescale_integrable (windowBasedBumpFunctions.theta b)
    (aux_TphiThree_theta_integrable b) ((2 : ℝ) ^ k) hA
  change Integrable ((aux_TphiThree_G b ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    aux_realRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.theta b)) : ℝ → ℝ)
  exact (aux_TphiThree_G_integrable b).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) htheta
theorem aux_TphiThree_phiZero_continuous (b : windowBasedBumpFunctions) (k : ℤ) :
    Continuous (windowBasedBumpFunctions.phiZero b k) := by
  have htheta : Continuous (aux_realRescaled ((2 : ℝ) ^ k)
      (windowBasedBumpFunctions.theta b)) := by
    unfold aux_realRescaled
    exact continuous_const.mul
      ((aux_TphiThree_theta_continuous b).comp (continuous_const.mul continuous_id))
  change Continuous (aux_realConvolution (aux_TphiThree_G b)
    (aux_realRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.theta b)))
  exact BddAbove.continuous_convolution_right_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ)
    (aux_TphiThree_rescaled_theta_bddAbove b ((2 : ℝ) ^ k))
    (aux_TphiThree_G_integrable b) htheta
theorem aux_TphiThree_phiThree_integrable (b : windowBasedBumpFunctions) (k : ℤ) :
    Integrable (windowBasedBumpFunctions.phiThree b k) := by
  have hB : (2 : ℝ) ^ (-k) ≠ 0 := by positivity
  change Integrable (fun x ↦ (2 : ℝ) ^ k *
    aux_realRescaled ((2 : ℝ) ^ (-k)) (windowBasedBumpFunctions.phiZero b k) x)
  exact (aux_TphiThree_rescale_integrable (windowBasedBumpFunctions.phiZero b k)
    (aux_TphiThree_phiZero_integrable b k) ((2 : ℝ) ^ (-k)) hB).const_mul _
theorem aux_TphiThree_phiThree_continuous (b : windowBasedBumpFunctions) (k : ℤ) :
    Continuous (windowBasedBumpFunctions.phiThree b k) := by
  unfold windowBasedBumpFunctions.phiThree aux_realRescaled
  have hinner : Continuous (fun x : ℝ => ((2 : ℝ) ^ (-k))⁻¹ * x) :=
    continuous_const.mul continuous_id
  have hrescaled : Continuous (fun x : ℝ => ((2 : ℝ) ^ (-k))⁻¹ *
      windowBasedBumpFunctions.phiZero b k (((2 : ℝ) ^ (-k))⁻¹ * x)) :=
    continuous_const.mul ((aux_TphiThree_phiZero_continuous b k).comp hinner)
  exact continuous_const.mul hrescaled
theorem aux_TphiThree_phiThree_schwartz
    (b : windowBasedBumpFunctions) (k : ℤ) :
    ∃ Phi : SchwartzMap ℝ ℂ, ∀ x : ℝ,
      Phi x = (windowBasedBumpFunctions.phiThree b k x : ℂ) := by
  let F : ℝ → ℂ := FourierTransform.fourier
    (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))
  let H : SchwartzMap ℝ ℂ :=
    (aux_TphiThree_phiThree_fourier_compact b k).toSchwartzMap
      (aux_TphiThree_phiThree_fourier_contDiff b k)
  let Phi : SchwartzMap ℝ ℂ := FourierTransformInv.fourierInv H
  refine ⟨Phi, ?_⟩
  intro x
  have hH : (H : ℝ → ℂ) = F := by
    funext xi
    rfl
  have hH_int : Integrable (H : ℝ → ℂ) := H.integrable
  have hF_int : Integrable F := by
    rw [← hH]
    exact hH_int
  have hphi : Integrable (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) :=
    (aux_TphiThree_phiThree_integrable b k).ofReal
  have hphi_cont : Continuous (fun x : ℝ ↦
      (windowBasedBumpFunctions.phiThree b k x : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (aux_TphiThree_phiThree_continuous b k)
  change FourierTransformInv.fourierInv H x = _
  rw [SchwartzMap.fourierInv_coe]
  rw [hH]
  exact congrFun (hphi_cont.fourierInv_fourier_eq hphi hF_int) x
noncomputable def phiThreeSchwartz (b : windowBasedBumpFunctions) (k : ℤ) :
    SchwartzMap ℝ ℝ :=
  (Classical.choose (aux_TphiThree_phiThree_schwartz b k)).postcompCLM
    (𝕜 := ℝ) Complex.reCLM
theorem aux_thetaPrimitive_bracket_le_two_of_abs_le_twice (x z : ℝ)
    (h : |x| ≤ 2 * |z|) :
    bracketBump z ≤ 2 * bracketBump x := by
  rw [bracketBump, bracketBump]
  rw [show (1 + |z|)⁻¹ = 1 / (1 + |z|) by field_simp,
    show 2 * (1 + |x|)⁻¹ = 2 / (1 + |x|) by field_simp]
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + |z|)
    (by positivity : 0 < 1 + |x|)).2
  nlinarith [abs_nonneg z]
theorem aux_thetaPrimitive_conv_theta_eq_interval (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    aux_realConvolution (aux_indicator (Set.Ici 0))
      (fun z : ℝ => f z - aux_realRescaled 2 (fun w : ℝ => f w) z) x =
      ∫ z : ℝ in x / 2..x, f z := by
  let θ : ℝ → ℝ := fun z => f z - aux_realRescaled 2 (fun w : ℝ => f w) z
  have hθ : Integrable θ := by
    dsimp [θ]
    exact f.integrable.sub
      ((f.integrable.comp_mul_left' (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul _)
  have hfirst :
      aux_realConvolution (aux_indicator (Set.Ici 0)) θ x =
        ∫ z : ℝ in Set.Iic x, θ z := by
    unfold aux_realConvolution aux_indicator
    rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    rw [← integral_sub_left_eq_self (fun z : ℝ => (Set.Iic x).indicator θ z) volume x]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ Set.Ici (0 : ℝ)
    · have hmem : x - y ∈ Set.Iic x := by
        change x - y ≤ x
        exact sub_le_self x hy
      simp [hy, hmem]
    · have hnot : x - y ∉ Set.Iic x := by
        change ¬ x - y ≤ x
        intro h
        apply hy
        change 0 ≤ y
        linarith
      simp [hy, hnot]
  rw [show (fun z : ℝ => f z - aux_realRescaled 2 (fun w : ℝ => f w) z) = θ by rfl,
    hfirst]
  have hφIic (a : ℝ) : IntegrableOn (fun z : ℝ => f z) (Set.Iic a) :=
    f.integrable.integrableOn
  have hscaled :
      (∫ z : ℝ in Set.Iic x, aux_realRescaled 2 (fun w : ℝ => f w) z) =
        ∫ z : ℝ in Set.Iic (x / 2), f z := by
    let g : ℝ → ℝ := (Set.Iic (x / 2)).indicator (fun z : ℝ => f z)
    have hchange := Measure.integral_comp_inv_mul_left g (2 : ℝ)
    have hfun : (fun z : ℝ => (Set.Iic x).indicator
          (aux_realRescaled 2 (fun w : ℝ => f w)) z) =
        fun z : ℝ => (2 : ℝ)⁻¹ * g ((2 : ℝ)⁻¹ * z) := by
      funext z
      simp only [aux_realRescaled, g, Set.indicator_apply]
      by_cases hz : z ≤ x
      · have hz' : (2 : ℝ)⁻¹ * z ≤ x / 2 := by nlinarith
        simp [hz, hz']
      · have hz' : ¬ (2 : ℝ)⁻¹ * z ≤ x / 2 := by
          intro h
          apply hz
          nlinarith
        simp [hz, hz']
    rw [← MeasureTheory.integral_indicator measurableSet_Iic, hfun,
      MeasureTheory.integral_const_mul, hchange]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul]
    rw [show (2 : ℝ)⁻¹ * (2 * ∫ y : ℝ, g y) = ∫ y : ℝ, g y by ring,
      MeasureTheory.integral_indicator measurableSet_Iic]
  change (∫ z : ℝ in Set.Iic x,
      f z - aux_realRescaled 2 (fun w : ℝ => f w) z) = _
  have hrescaleIic : IntegrableOn
      (aux_realRescaled 2 (fun w : ℝ => f w)) (Set.Iic x) := by
    exact ((f.integrable.comp_mul_left' (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul _).integrableOn
  rw [MeasureTheory.integral_sub (hφIic x) hrescaleIic, hscaled]
  exact intervalIntegral.integral_Iic_sub_Iic (hφIic (x / 2)) (hφIic x)
theorem aux_thetaPrimitive_tilde_eq_interval
    (b : windowBasedBumpFunctions) (x : ℝ) :
    windowBasedBumpFunctions.thetaTilde b x =
      ∫ z : ℝ in x / 2..x, b.phi0 z := by
  change aux_realConvolution (aux_indicator (Set.Ici 0))
    (fun z : ℝ => b.phi0 z - aux_realRescaled 2 (fun w : ℝ => b.phi0 w) z) x = _
  exact aux_thetaPrimitive_conv_theta_eq_interval b.phi0 x
theorem aux_thetaPrimitive_abs_le_two_abs_of_mem_uIcc_half (x z : ℝ)
    (hz : z ∈ Set.uIcc (x / 2) x) :
    |x| ≤ 2 * |z| := by
  rcases Set.mem_uIcc.mp hz with hz | hz
  · have hxnonneg : 0 ≤ x := by linarith
    have hznonneg : 0 ≤ z := le_trans (by linarith [hxnonneg]) hz.1
    rw [abs_of_nonneg hxnonneg, abs_of_nonneg hznonneg]
    linarith
  · have hxnonpos : x ≤ 0 := by linarith
    have hznonpos : z ≤ 0 := le_trans hz.2 (by linarith [hxnonpos])
    rw [abs_of_nonpos hxnonpos, abs_of_nonpos hznonpos]
    linarith
theorem aux_thetaPrimitive_tilde_eq_primitive_difference
    (b : windowBasedBumpFunctions) (x : ℝ) :
    windowBasedBumpFunctions.thetaTilde b x =
      (∫ z : ℝ in 0..x, b.phi0 z) - ∫ z : ℝ in 0..x / 2, b.phi0 z := by
  rw [aux_thetaPrimitive_tilde_eq_interval]
  symm
  exact intervalIntegral.integral_interval_sub_left
    b.phi0.integrable.intervalIntegrable b.phi0.integrable.intervalIntegrable
theorem aux_thetaPrimitive_tilde_hasDerivAt (b : windowBasedBumpFunctions) (x : ℝ) :
    HasDerivAt (windowBasedBumpFunctions.thetaTilde b)
      (windowBasedBumpFunctions.theta b x) x := by
  let F : ℝ → ℝ := fun x => ∫ z : ℝ in 0..x, b.phi0 z
  have hFderiv (y : ℝ) : HasDerivAt F (b.phi0 y) y := by
    exact intervalIntegral.integral_hasDerivAt_right b.phi0.integrable.intervalIntegrable
      (b.phi0.continuous.stronglyMeasurableAtFilter volume (nhds y))
      b.phi0.continuous.continuousAt
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (1 / 2 : ℝ)
  rw [show windowBasedBumpFunctions.thetaTilde b =
      fun y : ℝ => F y - F (y / 2) by
        funext y
        exact aux_thetaPrimitive_tilde_eq_primitive_difference b y]
  have hd := (hFderiv x).sub ((hFderiv (x / 2)).comp x hhalf)
  have hfun : (F - F ∘ fun y : ℝ => y / 2) =
      fun y : ℝ => F y - F (y / 2) := by
    funext y
    rfl
  rw [hfun] at hd
  simpa [windowBasedBumpFunctions.theta, aux_realRescaled, div_eq_mul_inv, mul_comm] using hd
noncomputable def aux_thetaSchwartz (b : windowBasedBumpFunctions) :
    SchwartzMap ℝ ℝ :=
  b.phi0 - (2 : ℝ)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ((2 : ℝ)⁻¹) (by norm_num))) b.phi0
theorem aux_thetaSchwartz_apply (b : windowBasedBumpFunctions) (x : ℝ) :
    aux_thetaSchwartz b x = windowBasedBumpFunctions.theta b x := by
  simp [aux_thetaSchwartz, windowBasedBumpFunctions.theta, aux_realRescaled,
    ContinuousLinearEquiv.smulLeft_apply_apply]
theorem aux_schwartzBracketDecay (f : SchwartzMap ℝ ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * bracketBump x ^ N := by
  let C : ℝ := (2 : ℝ) ^ N *
    (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hmain (x : ℝ) : (1 + ‖x‖) ^ N * ‖f x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero, C] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (N, 0)) (k := N) (n := 0) (by rfl) (by rfl) f x)
  have hC : 0 ≤ C := by
    have hx := hmain 0
    exact (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans hx
  refine ⟨C, hC, ?_⟩
  intro x
  have hden : 0 < (1 + |x|) ^ N := pow_pos (by positivity) _
  have hmain' : (1 + |x|) ^ N * |f x| ≤ C := by
    simpa [Real.norm_eq_abs] using hmain x
  have hdiv : |f x| ≤ C / (1 + |x|) ^ N :=
    (le_div_iff₀ hden).mpr (by simpa [mul_comm] using hmain')
  calc
    |f x| ≤ C / (1 + |x|) ^ N := hdiv
    _ = C * bracketBump x ^ N := by
      rw [div_eq_mul_inv, bracketBump, inv_pow]
theorem aux_bracketDecayWeighted (g : ℝ → ℝ) (C : ℝ) (k : ℕ) (hC : 0 ≤ C)
    (hdecay : ∀ x : ℝ, |g x| ≤ C * bracketBump x ^ k) :
    ∀ x : ℝ, ‖x‖ ^ k * ‖g x‖ ≤ C := by
  intro x
  have hbr_nonneg : 0 ≤ bracketBump x := by
    rw [bracketBump]
    positivity
  have hx : |x| * bracketBump x ≤ 1 := by
    rw [bracketBump]
    exact (div_le_one₀ (by positivity)).mpr (by linarith [abs_nonneg x])
  have hpow : (|x| * bracketBump x) ^ k ≤ 1 := by
    calc
      (|x| * bracketBump x) ^ k ≤ 1 ^ k :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hbr_nonneg) hx k
      _ = 1 := one_pow _
  calc
    ‖x‖ ^ k * ‖g x‖ = |x| ^ k * |g x| := by simp [Real.norm_eq_abs]
    _ ≤ |x| ^ k * (C * bracketBump x ^ k) := by
      exact mul_le_mul_of_nonneg_left (hdecay x) (pow_nonneg (abs_nonneg _) _)
    _ = C * (|x| * bracketBump x) ^ k := by ring
    _ ≤ C * 1 := by exact mul_le_mul_of_nonneg_left hpow hC
    _ = C := mul_one _
theorem aux_intervalPrimitive_bracketDecay
    (f : SchwartzMap ℝ ℝ) (g : ℝ → ℝ)
    (hinterval : ∀ x : ℝ, g x = ∫ z : ℝ in x / 2..x, f z)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C * bracketBump x ^ N := by
  obtain ⟨C, hC, hphi⟩ := aux_schwartzBracketDecay f (N + 1)
  refine ⟨C * (2 : ℝ) ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro u
  rw [hinterval]
  have hBnonneg : 0 ≤ bracketBump u := by
    rw [bracketBump]
    positivity
  have hpoint (z : ℝ) (hz : z ∈ Set.uIcc (u / 2) u) :
      |f z| ≤ C * (2 * bracketBump u) ^ (N + 1) := by
    have hbr : bracketBump z ≤ 2 * bracketBump u :=
      aux_thetaPrimitive_bracket_le_two_of_abs_le_twice u z
        (aux_thetaPrimitive_abs_le_two_abs_of_mem_uIcc_half u z hz)
    have hbrpow : bracketBump z ^ (N + 1) ≤ (2 * bracketBump u) ^ (N + 1) :=
      pow_le_pow_left₀ (by rw [bracketBump]; positivity) hbr _
    exact (hphi z).trans (mul_le_mul_of_nonneg_left hbrpow hC)
  have hint :
      ‖∫ z : ℝ in u / 2..u, f z‖ ≤
        (C * (2 * bracketBump u) ^ (N + 1)) * |u - u / 2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    simpa only [Real.norm_eq_abs] using hpoint z (uIoc_subset_uIcc hz)
  have huB : |u| * bracketBump u ≤ 1 := by
    rw [bracketBump, show |u| * (1 + |u|)⁻¹ = |u| / (1 + |u|) by field_simp]
    have hden : 0 < 1 + |u| := by positivity
    exact (div_le_one₀ hden).2 (by linarith [abs_nonneg u])
  rw [← Real.norm_eq_abs] at hint
  calc
    ‖∫ z : ℝ in u / 2..u, f z‖ ≤
        (C * (2 * bracketBump u) ^ (N + 1)) * |u - u / 2| := hint
    _ = (C * (2 : ℝ) ^ N) * (|u| * bracketBump u) *
        bracketBump u ^ N := by
      rw [show |u - u / 2| = |u| / 2 by
          rw [show u - u / 2 = u / 2 by ring, abs_div]
          norm_num,
        mul_pow]
      ring
    _ ≤ (C * (2 : ℝ) ^ N) * bracketBump u ^ N := by
      have hcoeff : 0 ≤ C * (2 : ℝ) ^ N := mul_nonneg hC (by positivity)
      have hpow : 0 ≤ bracketBump u ^ N := pow_nonneg hBnonneg _
      nlinarith [mul_nonneg hcoeff hpow]
noncomputable def aux_primitiveSchwartz (g : ℝ → ℝ) (h : SchwartzMap ℝ ℝ)
    (hD : ∀ x, HasDerivAt g (h x) x)
    (hzero : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖g x‖ ≤ C) :
    SchwartzMap ℝ ℝ :=
  SchwartzMap.mk g
    (by
      rw [contDiff_infty_iff_deriv]
      constructor
      · intro x
        exact (hD x).differentiableAt
      · have hderiv : deriv g = (h : ℝ → ℝ) := by
          funext x
          exact (hD x).deriv
        rw [hderiv]
        exact h.smooth ⊤)
    (by
      intro k n
      cases n with
      | zero =>
          rcases hzero k with ⟨C, hC⟩
          refine ⟨C, ?_⟩
          intro x
          simpa only [norm_iteratedFDeriv_zero] using hC x
      | succ n =>
          obtain ⟨C, hC, hbound⟩ := h.decay k n
          refine ⟨C, ?_⟩
          intro x
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            iteratedDeriv_succ']
          have hderiv : deriv g = (h : ℝ → ℝ) := by
            funext y
            exact (hD y).deriv
          rw [hderiv]
          simpa only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound x)
noncomputable def aux_intervalPrimitiveSchwartz
    (f : SchwartzMap ℝ ℝ) (g : ℝ → ℝ) (h : SchwartzMap ℝ ℝ)
    (hderiv : ∀ x : ℝ, HasDerivAt g (h x) x)
    (hinterval : ∀ x : ℝ, g x = ∫ z : ℝ in x / 2..x, f z) :
    SchwartzMap ℝ ℝ :=
  aux_primitiveSchwartz g h hderiv (by
    intro N
    obtain ⟨C, hC, hg⟩ := aux_intervalPrimitive_bracketDecay f g hinterval N
    exact ⟨C, aux_bracketDecayWeighted g C N hC hg⟩)
noncomputable def aux_translateSchwartz (a : ℝ) (psi : SchwartzMap ℝ ℝ) :
    SchwartzMap ℝ ℝ :=
  SchwartzMap.compCLM ℝ (g := fun x : ℝ ↦ x - a)
    (by fun_prop)
    (by
      refine ⟨1, 1 + |a|, ?_⟩
      intro x
      simp only [pow_one]
      calc
        ‖x‖ = |x| := Real.norm_eq_abs _
        _ = |(x - a) + a| := by congr 1; ring
        _ ≤ |x - a| + |a| := abs_add_le _ _
        _ ≤ (1 + |a|) * (1 + |x - a|) := by
          nlinarith [abs_nonneg (x - a), abs_nonneg a]
        _ = (1 + |a|) * (1 + ‖x - a‖) := by rw [Real.norm_eq_abs]) psi
noncomputable def aux_thetaTildeSchwartz (b : windowBasedBumpFunctions) :
    SchwartzMap ℝ ℝ :=
  aux_intervalPrimitiveSchwartz b.phi0 (windowBasedBumpFunctions.thetaTilde b)
    (aux_thetaSchwartz b)
    (by
      intro x
      rw [aux_thetaSchwartz_apply]
      exact aux_thetaPrimitive_tilde_hasDerivAt b x)
    (aux_thetaPrimitive_tilde_eq_interval b)
noncomputable def thetaTildeSchwartz (b : windowBasedBumpFunctions) :
    SchwartzMap ℝ ℝ :=
  aux_thetaTildeSchwartz b
noncomputable def aux_thetaTildeFourier (b : windowBasedBumpFunctions) :
    ℝ → ℂ :=
  FourierTransform.fourier
    (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))
noncomputable def aux_TthetaTildeFourier (b : windowBasedBumpFunctions) :
    ℝ → ℂ :=
  FourierTransform.fourier
    (fun x : ℝ => (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))
noncomputable def phiFourSchwartz (b : windowBasedBumpFunctions) (k : ℤ) :
    SchwartzMap ℝ ℝ :=
  ((2 : ℝ) ^ k) •
    aux_translateSchwartz ((2 : ℝ) ^ (-k)) (aux_thetaTildeSchwartz b)
noncomputable def tBumpSchwartz (phi : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.derivCLM ℝ ℝ
    (SchwartzMap.smulLeftCLM ℝ (fun u : ℝ ↦ u) phi)
end
end Auto


