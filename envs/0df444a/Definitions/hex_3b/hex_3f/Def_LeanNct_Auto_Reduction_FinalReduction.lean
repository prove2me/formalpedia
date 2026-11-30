-- Prove2me | Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
-- name    : LeanNct_Auto_Reduction_FinalReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:23:02.876167+00:00
-- url     : https://prove2.me/theorems/3b3fb420-b3a5-528b-a070-6a0987d1bc0b
-- title:
--   Final Reduction
-- statement:
--   Definitions and structural lemmas for Final Reduction, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_ef.hex_51.Thm_Auto_SchwartzMap_memW0
public import Theorems.hex_29.hex_b1.Thm_Auto_aux_fourier_tensor_two_eq
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_03.hex_3c.Thm_Auto_aux_twistedAverage_memLp
public import Theorems.hex_fa.hex_bd.Thm_Auto_integralFct
public import Theorems.hex_6e.hex_2f.Thm_Auto_integralFctKernelSchwartz_apply
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply
public import Theorems.hex_62.hex_ac.Thm_Auto_phiFourSupport
public import Theorems.hex_6a.hex_4b.Thm_Auto_phiFour_fourier_pair_eq
public import Theorems.hex_c6.hex_f2.Thm_Auto_tBumpSchwartz_apply
public import Theorems.hex_97.hex_89.Thm_Auto_thetaDecay
public import Theorems.hex_8b.hex_f0.Thm_Auto_thetaPrimitive
public import Theorems.hex_fa.hex_a8.Thm_Auto_thetaTOffcenter
public import Theorems.hex_bf.hex_5a.Thm_Auto_thetaTildeFourier_deriv_bound
public import Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
noncomputable def variationExponent (n : ℕ) : ℝ :=
  1 - (2 : ℝ) ^ (-(n : ℝ) + 2)
noncomputable def unitIntervalIndicator : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
abbrev ReductionNormalizedTuple (n : ℕ) :=
  {f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ //
    ∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2)) volume = 1}
abbrev aux_dyadicChain (J : ℕ) := TwistedDyadicChain J
abbrev aux_scaleChain (J : ℕ) := TwistedScaleChain J
noncomputable def aux_jumpEnergy {n : ℕ} (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (J : ℕ)
    (t : aux_scaleChain J) : ℝ≥0∞ :=
  twistedJumpEnergy chi (fun i x ↦ f i x) J t
noncomputable def aux_dyadicJumpEnergy {n : ℕ} (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (J : ℕ)
    (k : aux_dyadicChain J) : ℝ≥0∞ :=
  twistedDyadicJumpEnergy chi (fun i x ↦ f i x) J k
def aux_mainAuxiliaryFourierHypotheses (psi : ℝ → ℝ) : Prop :=
  Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) ∧
    ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) xi‖ ≤ 1
def aux_mainAuxiliaryHypotheses (psi : SchwartzMap ℝ ℝ) : Prop :=
  aux_mainAuxiliaryFourierHypotheses (fun x ↦ psi x)
def aux_mainAuxiliaryTwoHypotheses (psi : SchwartzMap ℝ ℝ) : Prop :=
  aux_mainAuxiliaryHypotheses psi ∧
    ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (FourierTransform.fourier
        (Auto.aux_T (fun x : ℝ ↦ (psi x : ℂ))) ) xi‖ ≤ 1
def aux_variationBound {n : ℕ} (C : ℝ) (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) : Prop :=
  ∀ J : ℕ, 0 < J → ∀ t : aux_scaleChain J,
    aux_jumpEnergy chi f J t ≤
      ENNReal.ofReal C * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
def aux_dyadicVariationBound {n : ℕ} (C : ℝ) (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) : Prop :=
  ∀ J : ℕ, 0 < J → ∀ k : aux_dyadicChain J,
    aux_dyadicJumpEnergy chi f J k ≤
      ENNReal.ofReal C * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
noncomputable def C_mainAuxOne (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 4 * C_inductPositiveTermsReductionWhitneyProduct n
noncomputable def aux_mainAuxOne_windowSchwartz (psi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) : SchwartzMap ℝ ℝ :=
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht.ne'))
  t⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e psi
noncomputable def aux_mainAuxOne_scaledWindowSchwartz (psi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) : SchwartzMap ℝ ℝ :=
  (2 : ℝ) ^ (-2 : ℤ) • aux_mainAuxOne_windowSchwartz psi t ht
noncomputable def aux_shortLong_scaleKernel
    (phi : SchwartzMap ℝ ℝ) (t : ℝ) : ℝ → ℝ :=
  fun s ↦ t⁻¹ * phi (t⁻¹ * s)
theorem aux_shortLong_scaleKernel_memLp (phi : SchwartzMap ℝ ℝ) (t : ℝ) :
    MemLp (aux_shortLong_scaleKernel phi t) 2 volume := by
  by_cases ht : t = 0
  · subst t
    have : aux_shortLong_scaleKernel phi 0 = 0 := by
      funext s
      simp [aux_shortLong_scaleKernel]
    rw [this]
    exact MemLp.zero
  · have hmeas : AEStronglyMeasurable (aux_shortLong_scaleKernel phi t) volume := by
      change AEStronglyMeasurable (fun s : ℝ ↦ t⁻¹ * phi (t⁻¹ * s)) (volume : Measure ℝ)
      exact (continuous_const.mul
        (phi.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hmeas).mpr
    have hsq : Integrable (fun s : ℝ ↦ phi s ^ 2) (volume : Measure ℝ) :=
        (phi.memLp 2).integrable_sq
    have hrescale : Integrable (fun s : ℝ ↦
        t⁻¹ ^ 2 * phi (t⁻¹ * s) ^ 2) (volume : Measure ℝ) :=
      (hsq.comp_mul_left' (inv_ne_zero ht)).const_mul (t⁻¹ ^ 2)
    have heq : (fun s : ℝ ↦ aux_shortLong_scaleKernel phi t s ^ 2) =
        fun s ↦ t⁻¹ ^ 2 * phi (t⁻¹ * s) ^ 2 := by
      funext s
      dsimp [aux_shortLong_scaleKernel]
      ring
    rw [heq]
    exact hrescale
noncomputable def aux_shortLong_averageLp {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (aux_twistedAverage_memLp hn f.1 (aux_shortLong_scaleKernel phi t)
    (aux_shortLong_scaleKernel_memLp phi t)).toLp _
noncomputable def aux_shortLong_intEnergy (d : ℤ → ℤ → ℝ≥0∞) {J : ℕ}
    (t : Fin (J + 1) → ℤ) : ℝ≥0∞ :=
  ∑ j : Fin J, d (t j.succ) (t j.castSucc)
noncomputable def C_mainBumpOneLongOne (n : ℕ) : ℝ :=
  (2 * C_uniPair) ^ 2 * C_mainAuxOne n
noncomputable def aux_mainBumpOneLongOne_psi
    (phi0 phi1 : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  (2 * C_uniPair)⁻¹ • (phi0 - phi1)
noncomputable def C_mainBumpOneLongTwo (n : ℕ) : ℝ :=
  2 * C_inductPositiveTermsReductionNonWhitneySkip n
noncomputable def aux_mainBumpOneLongTwo_pairEnergy {n : ℕ}
    (phi0 phi1 : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (a : ℤ → ℝ) (m : ℕ) : ℝ≥0∞ :=
  eLpNorm
    (fun x ↦ twistedAverageAtScale (a (m : ℤ)) (fun u ↦ phi0 u)
          (fun i y ↦ f.1 i y) x -
        twistedAverageAtScale (a ((m : ℤ) + 1)) (fun u ↦ phi1 u)
          (fun i y ↦ f.1 i y) x)
    2 volume ^ 2
noncomputable def C_mainBumpOneLong (n : ℕ) : ℝ :=
  2 * (C_mainBumpOneLongOne n + C_mainBumpOneLongTwo n)
noncomputable def C_mainBumpOne (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 4 * (3 * C_uniPair) ^ 2 * C_mainAuxOne n +
    2 * C_mainBumpOneLong n
noncomputable def aux_mainBumpOne_psi
    (phi : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  (3 * C_uniPair)⁻¹ • phi
noncomputable def C_mainAuxTwo (n : ℕ) : ℝ :=
  24 * C_mainAuxOne n
noncomputable def C_mainBumpTwo (n : ℕ) : ℝ :=
  C_mainAuxTwo n * C_absDerivFourierTPhiThreeLe 2 ^ 2
noncomputable def aux_mainBumpTwo_psi (b : windowBasedBumpFunctions)
    (k : ℤ) : SchwartzMap ℝ ℝ :=
  (C_absDerivFourierTPhiThreeLe 2)⁻¹ • phiThreeSchwartz b k
def aux_mainBumpTwo_scaleMul (lambda : ℝ) (hlambda : 0 < lambda)
    {J : ℕ} (t : aux_scaleChain J) : aux_scaleChain J :=
  ⟨fun j ↦ lambda * t.1 j,
    ⟨by
      intro i j hij
      exact mul_lt_mul_of_pos_left (t.2.1 hij) hlambda,
    by
      intro j
      exact mul_pos hlambda (t.2.2 j)⟩⟩
noncomputable def C_leftBump (n : ℕ) : ℝ :=
  C_mainAuxTwo n * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2
noncomputable def aux_leftBump_psi (b : windowBasedBumpFunctions) :
    SchwartzMap ℝ ℝ :=
  ((2 : ℝ) ^ 14 * C_uniPair)⁻¹ • thetaTildeSchwartz b
noncomputable def aux_leftBumpOneShort_integralM
    (s : ℝ) (psi : SchwartzMap ℝ ℝ) : MKernel 1 :=
  fun y => aux_integralFctKernelAtScale s (fun x => psi x)
    (WithLp.toLp 2 ![y.1 0, y.2 0])
noncomputable def aux_leftBumpOneShort_scaleK
    (s : ℝ) (psi : SchwartzMap ℝ ℝ) (t : ℝ) : KKernel 1 :=
  fun z => t⁻¹ * Auto.aux_bf_realRescaled (s * t)
      (fun x => psi x) (z.1 0 + z.2) *
    Auto.aux_bf_realRescaled (s * t)
      (fun x => psi x) z.2
theorem aux_leftBumpOneShort_bracket_inv_mul_le (t x : ℝ) (ht : 1 ≤ t) :
    bracketBump (t⁻¹ * x) ≤ t * bracketBump x := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  change (1 + |t⁻¹ * x|)⁻¹ ≤ t * (1 + |x|)⁻¹
  rw [abs_mul, abs_inv, abs_of_pos htpos]
  rw [show (1 + t⁻¹ * |x|)⁻¹ = 1 / (1 + |x| / t) by
    field_simp [ne_of_gt htpos],
    show t * (1 + |x|)⁻¹ = t / (1 + |x|) by field_simp]
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + |x| / t)
    (by positivity : 0 < 1 + |x|)).2
  field_simp [ne_of_gt htpos]
  nlinarith [abs_nonneg x]
theorem aux_leftBumpOneShort_phiFour_rescaled_bound
    (b : windowBasedBumpFunctions) (k : ℤ) (t u : ℝ)
    (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    |Auto.aux_bf_realRescaled t
        (windowBasedBumpFunctions.phiFour b k) u| ≤
      (2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2 *
        bracketBump (u - t * (2 : ℝ) ^ (-k)) ^ 2 := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr htpos.le
  have hkpos : 0 ≤ (2 : ℝ) ^ k := (zpow_pos (by norm_num) _).le
  have hC : 0 ≤ C_thetaPrimitive 2 := by
    norm_num [C_thetaPrimitive, C_uniPair]
  let x : ℝ := u - t * (2 : ℝ) ^ (-k)
  have harg : t⁻¹ * u - (2 : ℝ) ^ (-k) = t⁻¹ * x := by
    dsimp [x]
    field_simp [ne_of_gt htpos]
  have htheta := (thetaPrimitive b 2 (by omega) (by norm_num [N_uniPair])).2.2.1
    (t⁻¹ * x)
  have hbr : bracketBump (t⁻¹ * x) ≤ t * bracketBump x :=
    aux_leftBumpOneShort_bracket_inv_mul_le t x ht.1
  have hbrsq : bracketBump (t⁻¹ * x) ^ 2 ≤ (t * bracketBump x) ^ 2 := by
    exact pow_le_pow_left₀ (by rw [bracketBump]; positivity) hbr 2
  have hB : 0 ≤ bracketBump x ^ 2 := by positivity
  change |t⁻¹ * ((2 : ℝ) ^ k *
      windowBasedBumpFunctions.thetaTilde b (t⁻¹ * u - (2 : ℝ) ^ (-k)))| ≤ _
  rw [harg, abs_mul, abs_mul, abs_of_nonneg htinv,
    abs_of_nonneg hkpos]
  calc
    t⁻¹ * ((2 : ℝ) ^ k * |windowBasedBumpFunctions.thetaTilde b (t⁻¹ * x)|) ≤
        t⁻¹ * ((2 : ℝ) ^ k * (C_thetaPrimitive 2 *
          bracketBump (t⁻¹ * x) ^ 2)) := by
          gcongr
    _ ≤ t⁻¹ * ((2 : ℝ) ^ k * (C_thetaPrimitive 2 *
          (t * bracketBump x) ^ 2)) := by
          gcongr
    _ = (2 : ℝ) ^ k * C_thetaPrimitive 2 * t * bracketBump x ^ 2 := by
          field_simp [ne_of_gt htpos]
    _ ≤ (2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2 * bracketBump x ^ 2 := by
          have htle : t ≤ 2 := ht.2
          have hbase : (2 : ℝ) ^ k * t ≤ (2 : ℝ) ^ k * 2 :=
            mul_le_mul_of_nonneg_left htle hkpos
          have hmain : (2 : ℝ) ^ k * C_thetaPrimitive 2 * t * bracketBump x ^ 2 ≤
              ((2 : ℝ) ^ k * 2) * C_thetaPrimitive 2 * bracketBump x ^ 2 := by
            calc
              (2 : ℝ) ^ k * C_thetaPrimitive 2 * t * bracketBump x ^ 2 =
                  ((2 : ℝ) ^ k * t) * (C_thetaPrimitive 2 * bracketBump x ^ 2) := by
                    ring
              _ ≤ ((2 : ℝ) ^ k * 2) * (C_thetaPrimitive 2 * bracketBump x ^ 2) :=
                mul_le_mul_of_nonneg_right hbase (mul_nonneg hC hB)
              _ = ((2 : ℝ) ^ k * 2) * C_thetaPrimitive 2 * bracketBump x ^ 2 := by
                ring
          calc
            (2 : ℝ) ^ k * C_thetaPrimitive 2 * t * bracketBump x ^ 2 ≤
                ((2 : ℝ) ^ k * 2) * C_thetaPrimitive 2 * bracketBump x ^ 2 := hmain
            _ = (2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2 * bracketBump x ^ 2 := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                norm_num
    _ = (2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2 *
        bracketBump (u - t * (2 : ℝ) ^ (-k)) ^ 2 := by rfl
theorem aux_leftBumpOneShort_scalar_identity (k : ℤ) (C : ℝ) :
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
      (((2 : ℝ) ^ (k + 1) * C) ^ 2) =
      4 * C ^ 2 * Real.rpow 2 ((k : ℝ) / 2) := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  rw [mul_pow]
  rw [show (2 : ℝ) ^ (k + 1) = Real.rpow 2 ((k + 1 : ℤ) : ℝ) by
    exact (Real.rpow_intCast 2 (k + 1)).symm]
  have hpow : (Real.rpow 2 ((k + 1 : ℤ) : ℝ)) ^ 2 =
      Real.rpow 2 (((k + 1 : ℤ) : ℝ) * 2) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_mul htwo.le _ _).symm
  rw [hpow]
  calc
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        (Real.rpow 2 (((k + 1 : ℤ) : ℝ) * 2) * C ^ 2) =
        (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
          Real.rpow 2 (((k + 1 : ℤ) : ℝ) * 2)) * C ^ 2 := by ring
    _ = Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2 +
          ((k + 1 : ℤ) : ℝ) * 2) * C ^ 2 := by
      congr 1
      exact (Real.rpow_add htwo _ _).symm
    _ = Real.rpow 2 (2 + (k : ℝ) / 2) * C ^ 2 := by
      congr 2
      push_cast
      ring
    _ = (Real.rpow 2 (2 : ℝ) * Real.rpow 2 ((k : ℝ) / 2)) * C ^ 2 := by
      congr 1
      exact Real.rpow_add htwo _ _
    _ = 4 * C ^ 2 * Real.rpow 2 ((k : ℝ) / 2) := by
      norm_num
      ring
theorem aux_leftBumpOneShort_scaledBracket_one_eq_rpow (x : ℝ) :
    scaledBracketBumpReal (3 / 2 : ℝ) 1 x =
      Real.rpow (bracketBump x) (3 / 2 : ℝ) := by
  unfold scaledBracketBumpReal bracketBump
  norm_num only [inv_one, one_mul]
  calc
    Real.rpow (1 + |x|) (-(3 / 2 : ℝ)) =
        (Real.rpow (1 + |x|) (3 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (by positivity) _
    _ = Real.rpow ((1 + |x|)⁻¹) (3 / 2 : ℝ) :=
      (Real.inv_rpow (by positivity) _).symm
theorem aux_leftBumpOneShort_bracket_le_div_sqrt_two (x : ℝ) :
    bracketBump x ≤ bracketBump (x / Real.sqrt 2) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  have hsqrt : 1 ≤ Real.sqrt 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt 2 := lt_of_lt_of_le zero_lt_one hsqrt
  unfold bracketBump
  rw [abs_div, abs_of_pos hsqrt_pos]
  apply (inv_le_inv₀ (by positivity : 0 < 1 + |x|)
    (by positivity : 0 < 1 + |x| / Real.sqrt 2)).mpr
  have hdiv : |x| / Real.sqrt 2 ≤ |x| := by
    apply (div_le_iff₀ hsqrt_pos).2
    nlinarith [abs_nonneg x]
  nlinarith
theorem aux_leftBumpOneShort_offcenter_second_term_le_whitney
    (v : RealPlane) :
    Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) *
      Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ) ≤
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (1 : Fin 2) v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (1 : Fin 2) v).2) := by
  have h0 : Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) ≤
      Real.rpow (bracketBump ((v.1 + v.2) / Real.sqrt 2)) (3 / 2 : ℝ) := by
    exact Real.rpow_le_rpow (by rw [bracketBump]; positivity)
      (aux_leftBumpOneShort_bracket_le_div_sqrt_two (v.1 + v.2)) (by norm_num)
  have h1base : Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ) ≤
      Real.rpow (bracketBump ((v.1 - v.2) / Real.sqrt 2)) (3 / 2 : ℝ) := by
    exact Real.rpow_le_rpow (by rw [bracketBump]; positivity)
      (aux_leftBumpOneShort_bracket_le_div_sqrt_two (v.1 - v.2)) (by norm_num)
  have hneg : bracketBump ((v.1 - v.2) / Real.sqrt 2) =
      bracketBump ((-v.1 + v.2) / Real.sqrt 2) := by
    rw [show (-v.1 + v.2) / Real.sqrt 2 =
        -((v.1 - v.2) / Real.sqrt 2) by ring]
    unfold bracketBump
    rw [abs_neg]
  have h1 : Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ) ≤
      Real.rpow (bracketBump ((-v.1 + v.2) / Real.sqrt 2)) (3 / 2 : ℝ) := by
    rw [← hneg]
    exact h1base
  have h0nonneg : 0 ≤ Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) :=
    Real.rpow_nonneg (by rw [bracketBump]; positivity) _
  have h1nonneg : 0 ≤ Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ) :=
    Real.rpow_nonneg (by rw [bracketBump]; positivity) _
  rw [W, if_neg (by decide : (1 : Fin 2) ≠ 0),
    aux_leftBumpOneShort_scaledBracket_one_eq_rpow,
    aux_leftBumpOneShort_scaledBracket_one_eq_rpow]
  exact mul_le_mul h0 h1 h1nonneg
    (Real.rpow_nonneg (by rw [bracketBump]; positivity) _)
theorem aux_leftBumpOneShort_offcenter_rhs_le_whitney (v : RealPlane) :
    C_thetaTOffcenter *
      (Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
          Real.rpow (bracketBump v.2) (3 / 2 : ℝ) +
        Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ)) ≤
      C_thetaTOffcenter * ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  have hfirst : Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
      Real.rpow (bracketBump v.2) (3 / 2 : ℝ) =
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (0 : Fin 2) v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (0 : Fin 2) v).2) := by
    rw [W, if_pos rfl, aux_leftBumpOneShort_scaledBracket_one_eq_rpow,
      aux_leftBumpOneShort_scaledBracket_one_eq_rpow]
  rw [Fin.sum_univ_two, ← hfirst]
  exact mul_le_mul_of_nonneg_left
    (by
      simpa [add_comm] using add_le_add_right
        (aux_leftBumpOneShort_offcenter_second_term_le_whitney v)
        (Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
          Real.rpow (bracketBump v.2) (3 / 2 : ℝ)))
    (by norm_num [C_thetaTOffcenter])
theorem aux_leftBumpOneShort_integrand_bound
    (b : windowBasedBumpFunctions) (k : ℤ) (t : ℝ)
    (ht : t ∈ Set.Icc (1 : ℝ) 2) (v : RealPlane) :
    |Auto.aux_bf_realRescaled t
        (windowBasedBumpFunctions.phiFour b k) v.1 *
      Auto.aux_bf_realRescaled t
        (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| ≤
      ((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) ^ 2 *
        (bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 *
          bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr htpos.le
  have htinvle : t⁻¹ ≤ 1 := (inv_le_one₀ htpos).2 ht.1
  have h0 := aux_leftBumpOneShort_phiFour_rescaled_bound b k t v.1 ht
  have h1 := aux_leftBumpOneShort_phiFour_rescaled_bound b k t v.2 ht
  have hA : 0 ≤ (2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2 :=
    mul_nonneg (zpow_pos (by norm_num) _).le
      (by norm_num [C_thetaPrimitive, C_uniPair])
  have hB0 : 0 ≤ bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 := by positivity
  have hB1 : 0 ≤ bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg htinv]
  calc
    |Auto.aux_bf_realRescaled t
          (windowBasedBumpFunctions.phiFour b k) v.1| *
        |Auto.aux_bf_realRescaled t
          (windowBasedBumpFunctions.phiFour b k) v.2| * t⁻¹ ≤
        (((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) *
          bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2) *
          (((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) *
            bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) * t⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ htinv
          exact mul_le_mul h0 h1 (abs_nonneg _)
            (mul_nonneg hA hB0)
    _ ≤ (((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) *
          bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2) *
          (((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) *
            bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) * 1 := by
          apply mul_le_mul_of_nonneg_left htinvle
          positivity
    _ = ((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) ^ 2 *
        (bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 *
          bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) := by ring
theorem aux_leftBumpOneShort_kernel_decay
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1) (v : RealPlane) :
    |Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
      integralFctKernel (windowBasedBumpFunctions.phiFour b k)
        (WithLp.toLp 2 ![v.1, v.2])| ≤
      (4 * C_thetaPrimitive 2 ^ 2 * C_thetaTOffcenter) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  let A : ℝ := (2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2
  let B : ℝ → ℝ := fun t =>
    bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 *
      bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2
  have hBcont : Continuous B := by
    dsimp [B]
    have h0 : Continuous (fun t : ℝ =>
        1 + |v.1 - t * (2 : ℝ) ^ (-k)|) := by fun_prop
    have h1 : Continuous (fun t : ℝ =>
        1 + |v.2 - t * (2 : ℝ) ^ (-k)|) := by fun_prop
    have h0ne : ∀ t : ℝ, 1 + |v.1 - t * (2 : ℝ) ^ (-k)| ≠ 0 := by
      intro t
      positivity
    have h1ne : ∀ t : ℝ, 1 + |v.2 - t * (2 : ℝ) ^ (-k)| ≠ 0 := by
      intro t
      positivity
    change Continuous (fun t : ℝ =>
      (1 + |v.1 - t * (2 : ℝ) ^ (-k)|)⁻¹ ^ 2 *
        (1 + |v.2 - t * (2 : ℝ) ^ (-k)|)⁻¹ ^ 2)
    exact ((h0.inv₀ h0ne).pow 2).mul ((h1.inv₀ h1ne).pow 2)
  have hBint : IntegrableOn B (Set.Icc (1 : ℝ) 2) := hBcont.integrableOn_Icc
  have hint : ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
      |Auto.aux_bf_realRescaled t
          (windowBasedBumpFunctions.phiFour b k) v.1 *
        Auto.aux_bf_realRescaled t
          (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| ≤
      A ^ 2 * ∫ t : ℝ in Set.Icc (1 : ℝ) 2, B t := by
    calc
      ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
          |Auto.aux_bf_realRescaled t
              (windowBasedBumpFunctions.phiFour b k) v.1 *
            Auto.aux_bf_realRescaled t
              (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| ≤
          ∫ t : ℝ in Set.Icc (1 : ℝ) 2, A ^ 2 * B t := by
            apply MeasureTheory.setIntegral_mono_of_nonneg
            · intro t ht
              exact abs_nonneg _
            · intro t ht
              simpa only [A, B] using
                aux_leftBumpOneShort_integrand_bound b k t ht v
            · exact hBint.const_mul _
      _ = A ^ 2 * ∫ t : ℝ in Set.Icc (1 : ℝ) 2, B t := by
        rw [integral_const_mul]
  have hc : 0 ≤ Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) :=
    Real.rpow_nonneg (by norm_num) _
  have hoff := thetaTOffcenter k hk v.1 v.2
  change |Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
      ∫ t : ℝ in Set.Icc 1 2,
        Auto.aux_bf_realRescaled t
          (windowBasedBumpFunctions.phiFour b k) v.1 *
        Auto.aux_bf_realRescaled t
          (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| ≤ _
  calc
    |Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        ∫ t : ℝ in Set.Icc 1 2,
          Auto.aux_bf_realRescaled t
            (windowBasedBumpFunctions.phiFour b k) v.1 *
          Auto.aux_bf_realRescaled t
            (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| =
        Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
          |∫ t : ℝ in Set.Icc 1 2,
            Auto.aux_bf_realRescaled t
              (windowBasedBumpFunctions.phiFour b k) v.1 *
            Auto.aux_bf_realRescaled t
              (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| := by
              rw [abs_mul, abs_of_nonneg hc]
    _ ≤ Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        ∫ t : ℝ in Set.Icc 1 2,
          |Auto.aux_bf_realRescaled t
              (windowBasedBumpFunctions.phiFour b k) v.1 *
            Auto.aux_bf_realRescaled t
              (windowBasedBumpFunctions.phiFour b k) v.2 * t⁻¹| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc
    _ ≤ Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        (A ^ 2 * ∫ t : ℝ in Set.Icc 1 2, B t) :=
      mul_le_mul_of_nonneg_left hint hc
    _ = 4 * C_thetaPrimitive 2 ^ 2 *
        (Real.rpow 2 ((k : ℝ) / 2) *
          ∫ t : ℝ in Set.Icc 1 2, B t) := by
          dsimp [A]
          calc
            Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
                (((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) ^ 2 *
                  ∫ t : ℝ in Set.Icc 1 2, B t) =
                (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
                  ((2 : ℝ) ^ (k + 1) * C_thetaPrimitive 2) ^ 2) *
                    ∫ t : ℝ in Set.Icc 1 2, B t := by ring
            _ = (4 * C_thetaPrimitive 2 ^ 2 * Real.rpow 2 ((k : ℝ) / 2)) *
                    ∫ t : ℝ in Set.Icc 1 2, B t := by
                  rw [aux_leftBumpOneShort_scalar_identity]
            _ = 4 * C_thetaPrimitive 2 ^ 2 *
                (Real.rpow 2 ((k : ℝ) / 2) *
                  ∫ t : ℝ in Set.Icc 1 2, B t) := by ring
    _ ≤ 4 * C_thetaPrimitive 2 ^ 2 *
        (C_thetaTOffcenter *
          (Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
              Real.rpow (bracketBump v.2) (3 / 2 : ℝ) +
            Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left
          · simpa only [B] using hoff
          · positivity
    _ ≤ 4 * C_thetaPrimitive 2 ^ 2 *
        (C_thetaTOffcenter * ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)) := by
          apply mul_le_mul_of_nonneg_left
          · exact aux_leftBumpOneShort_offcenter_rhs_le_whitney v
          positivity
    _ = (4 * C_thetaPrimitive 2 ^ 2 * C_thetaTOffcenter) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by ring
noncomputable def aux_leftBumpOneShort_whitneyNormalizer : ℝ :=
  4 * C_thetaPrimitive 2 ^ 2 * C_thetaTOffcenter
theorem aux_leftBumpOneShort_whitneyNormalizer_pos :
    0 < aux_leftBumpOneShort_whitneyNormalizer := by
  norm_num [aux_leftBumpOneShort_whitneyNormalizer, C_thetaPrimitive, C_uniPair,
    C_thetaTOffcenter]
theorem aux_leftBumpOneShort_normalized_decay
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1) (v : RealPlane) :
    |(aux_leftBumpOneShort_whitneyNormalizer)⁻¹ *
      Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
      integralFctKernel (windowBasedBumpFunctions.phiFour b k)
        (WithLp.toLp 2 ![v.1, v.2])| ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  let D : ℝ := aux_leftBumpOneShort_whitneyNormalizer
  let S : ℝ := ∑ u : Fin 2,
    scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)
  have hD : 0 < D := aux_leftBumpOneShort_whitneyNormalizer_pos
  have hraw : |Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
      integralFctKernel (windowBasedBumpFunctions.phiFour b k)
        (WithLp.toLp 2 ![v.1, v.2])| ≤ D * S := by
    dsimp [D, S, aux_leftBumpOneShort_whitneyNormalizer]
    exact aux_leftBumpOneShort_kernel_decay b k hk v
  change |D⁻¹ * Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
      integralFctKernel (windowBasedBumpFunctions.phiFour b k)
        (WithLp.toLp 2 ![v.1, v.2])| ≤ S
  calc
    |D⁻¹ * Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        integralFctKernel (windowBasedBumpFunctions.phiFour b k)
          (WithLp.toLp 2 ![v.1, v.2])| =
        |D⁻¹ * (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
          integralFctKernel (windowBasedBumpFunctions.phiFour b k)
            (WithLp.toLp 2 ![v.1, v.2]))| := by
      rw [mul_assoc]
    _ = D⁻¹ * |Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
          integralFctKernel (windowBasedBumpFunctions.phiFour b k)
            (WithLp.toLp 2 ![v.1, v.2])| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hD)]
    _ ≤ D⁻¹ * (D * S) :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hD.le)
    _ = S := by field_simp [ne_of_gt hD]
theorem aux_leftBumpOneShort_planeFourier_const_mul
    (c : ℝ) (M : RealPlane → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (fun v => c * M v) xi = c * aux_planeFourier M xi := by
  unfold aux_planeFourier
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  push_cast
  rw [Circle.smul_def, Circle.smul_def]
  ring
theorem aux_leftBumpOneShort_integralFct_plane_fourier_support
    (psi : SchwartzMap ℝ ℝ)
    (hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1) :
    Function.support (aux_planeFourier
      (fun v : RealPlane => integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2]))) ⊆
      {v : EuclideanSpace ℝ (Fin 2) |
        v 0 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
        v 1 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)} := by
  have hbase := integralFct psi hband 0
  have hcoord : (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![u 0, u 1]) : ℂ)) =
        fun u => (integralFctKernel (fun x : ℝ => psi x) u : ℂ) := by
    funext u
    congr 1
  intro z hz
  have hz' : z ∈ Function.support (FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (aux_integralFctKernelAtScale ((2 : ℝ) ^ (0 : ℤ))
          (fun x : ℝ => psi x) u : ℂ))) := by
    simpa [aux_planeFourier, hcoord, aux_integralFctKernelAtScale,
      Auto.rescaled] using hz
  exact hbase.2.2.2 (hbase.2.2.1 hz')
theorem aux_leftBumpOneShort_integralFct_plane_fourier_support_smul
    (psi : SchwartzMap ℝ ℝ)
    (hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (c : ℝ) :
    Function.support (aux_planeFourier
      (fun v : RealPlane => c * integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2]))) ⊆
      {v : EuclideanSpace ℝ (Fin 2) |
        v 0 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
        v 1 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)} := by
  intro z hz
  have hne := Function.mem_support.mp hz
  rw [aux_leftBumpOneShort_planeFourier_const_mul] at hne
  have hbase : aux_planeFourier
      (fun v : RealPlane => integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2])) z ≠ 0 := by
    intro hzero
    simp [hzero] at hne
  exact aux_leftBumpOneShort_integralFct_plane_fourier_support psi hband
    (Function.mem_support.mpr hbase)
theorem aux_leftBumpOneShort_phiFourSchwartz_support
    (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (phiFourSchwartz b k x : ℂ))) ⊆
        Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
  intro xi hxi
  have hraw : xi ∈ Function.support (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ))) := by
    simpa only [phiFourSchwartz_apply] using hxi
  exact (thetaPrimitive b 2 (by omega) (by norm_num [N_uniPair])).1.2
    ((phiFourSupport b k).1 hraw)
theorem aux_leftBumpOneShort_integralFct_base_symmetric
    (psi : SchwartzMap ℝ ℝ)
    (hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (v : RealPlane) :
    integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.1, v.2]) =
      integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.2, v.1]) := by
  have hsym := (integralFct psi hband 0).1
  simpa [aux_integralFctKernelAtScale, Auto.rescaled,
    aux_swapTwo] using hsym (WithLp.toLp 2 ![v.1, v.2])
theorem aux_leftBumpOneShort_integralFct_base_positive
    (psi : SchwartzMap ℝ ℝ)
    (hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (g : ℝ → ℝ) (hg : Auto.aux_bounded g) :
    0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
      g (u 0) * g (u 1) * integralFctKernel (fun x : ℝ => psi x) u := by
  have hpos := (integralFct psi hband 0).2.1 g hg
  simpa [aux_integralFctKernelAtScale, Auto.rescaled] using hpos
noncomputable def aux_leftBumpOneShort_integralFctWhitneyData
    (psi : SchwartzMap ℝ ℝ)
    (hann : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2))
    (hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hnonzero : (fun v : RealPlane =>
      c * integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.1, v.2])) ≠ 0)
    (hfourier : Function.support (aux_planeFourier
      (fun v : RealPlane =>
        c * integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.1, v.2]))) ⊆
        {v : EuclideanSpace ℝ (Fin 2) |
          v 0 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
          v 1 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)})
    (hdiag : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ => aux_planeFourier
          (fun v : RealPlane =>
            c * integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.1, v.2]))
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1)
    (hdecay : ∀ v : RealPlane,
      |c * integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.1, v.2])| ≤
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)) :
    WhitneyKernelData where
  kernel := fun v => c * integralFctKernel (fun x : ℝ => psi x)
    (WithLp.toLp 2 ![v.1, v.2])
  kernel_schwartz := c • integralFctKernelSchwartz psi hann
  kernel_schwartz_eq := by
    intro u
    rw [smul_apply, integralFctKernelSchwartz_apply]
    simp only [smul_eq_mul]
    congr 2
    ext i
    fin_cases i <;> rfl
  kernel_memW0 := by
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] RealPlane :=
      (EuclideanSpace.equiv (Fin 2) ℝ).trans
        (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
    have hK : MemW0 (c • integralFctKernelSchwartz psi hann) := SchwartzMap.memW0 _
    have hraw := aux_memW0_comp_continuousLinearEquiv hK e.symm
    convert hraw using 1
    funext v
    simp only [Function.comp_apply]
    rw [smul_apply, integralFctKernelSchwartz_apply]
    simp only [smul_eq_mul]
    change c * integralFctKernel (fun x : ℝ => psi x)
      (WithLp.toLp 2 ![v.1, v.2]) = _
    congr 2
  kernel_nonzero := hnonzero
  symmetric := by
    intro v
    dsimp
    rw [aux_leftBumpOneShort_integralFct_base_symmetric psi hband]
  positive := by
    intro g hg
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ RealPlane :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
        (MeasureTheory.volume_preserving_finTwoArrow ℝ)
    let G : RealPlane → ℝ := fun v =>
      g v.1 * g v.2 * integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2])
    have hG : (fun u : EuclideanSpace ℝ (Fin 2) =>
        g (u 0) * g (u 1) * integralFctKernel (fun x : ℝ => psi x) u) = G ∘ e := by
      funext u
      have hu : WithLp.toLp 2 ![u 0, u 1] = u := by
        ext i
        fin_cases i <;> rfl
      dsimp [G, e]
      simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply,
        MeasurableEquiv.finTwoArrow_apply]
      change g (u 0) * g (u 1) * integralFctKernel (fun x : ℝ => psi x) u =
        g (u 0) * g (u 1) * integralFctKernel (fun x : ℝ => psi x)
          (WithLp.toLp 2 ![u 0, u 1])
      rw [hu]
    have hbase := aux_leftBumpOneShort_integralFct_base_positive psi hband g hg
    have hplane : 0 ≤ ∫ v : RealPlane, G v := by
      rw [hG] at hbase
      exact (he.integral_comp' G) ▸ hbase
    rw [show (fun v : RealPlane =>
        g v.1 * g v.2 *
          (c * integralFctKernel (fun x : ℝ => psi x) (WithLp.toLp 2 ![v.1, v.2]))) =
        fun v => c * G v by
          funext v
          simp [G]
          ring, integral_const_mul]
    exact mul_nonneg hc hplane
  fourier_support := hfourier
  diagonal_derivative := hdiag
  decay := hdecay
noncomputable def aux_leftBumpOneShort_whitneyData
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (hnonzero : (fun v : RealPlane =>
      (aux_leftBumpOneShort_whitneyNormalizer)⁻¹ *
        Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        integralFctKernel (windowBasedBumpFunctions.phiFour b k)
          (WithLp.toLp 2 ![v.1, v.2])) ≠ 0)
    (hdiag : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ => aux_planeFourier
          (fun v : RealPlane =>
            (aux_leftBumpOneShort_whitneyNormalizer)⁻¹ *
              Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
              integralFctKernel (fun x : ℝ => phiFourSchwartz b k x)
                (WithLp.toLp 2 ![v.1, v.2]))
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1) :
    WhitneyKernelData := by
  let psi : SchwartzMap ℝ ℝ := phiFourSchwartz b k
  let c : ℝ := (aux_leftBumpOneShort_whitneyNormalizer)⁻¹ *
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)
  have hann : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
    dsimp [psi]
    exact aux_leftBumpOneShort_phiFourSchwartz_support b k
  have hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1 := by
    intro xi hxi
    have hraw : xi ∈ Function.support (FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ))) := by
      simpa only [psi, phiFourSchwartz_apply] using hxi
    simpa [aux_frequencyAnnulus] using (phiFourSupport b k).1 hraw
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg
      (inv_nonneg.mpr aux_leftBumpOneShort_whitneyNormalizer_pos.le)
      (Real.rpow_nonneg (by norm_num) _)
  have hfourier : Function.support (aux_planeFourier
      (fun v : RealPlane => c * integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2]))) ⊆
      {v : EuclideanSpace ℝ (Fin 2) |
        v 0 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
        v 1 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)} :=
    aux_leftBumpOneShort_integralFct_plane_fourier_support_smul psi hband c
  have hdecay : ∀ v : RealPlane,
      |c * integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2])| ≤
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
    intro v
    simpa only [c, psi, phiFourSchwartz_apply] using
      aux_leftBumpOneShort_normalized_decay b k hk v
  apply aux_leftBumpOneShort_integralFctWhitneyData psi hann hband c hc
  · simpa only [c, psi, phiFourSchwartz_apply] using hnonzero
  · exact hfourier
  · simpa only [c, psi] using hdiag
  · exact hdecay
theorem aux_leftBumpOneShort_pair_deriv_bound
    (q : ℝ → ℂ) (hq : ContDiff ℝ 2 q)
    (C : ℝ) (hC : 0 ≤ C)
    (hqbound : ∀ m : ℕ, m ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv m q x‖ ≤ C) :
    ∀ m : ℕ, m ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv m (fun z : ℝ => q z * q (-z)) x‖ ≤ (2 : ℝ) ^ m * C ^ 2 := by
  intro m hm x
  have hneg : ContDiffAt ℝ (m : ℕ∞) (fun z : ℝ => q (-z)) x := by
    apply ((hq.comp (by fun_prop)).of_le (m := (m : WithTop ℕ∞)) ?_).contDiffAt
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast hm
  have hpos : ContDiffAt ℝ (m : ℕ∞) q x := by
    apply (hq.of_le (m := (m : WithTop ℕ∞)) ?_).contDiffAt
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast hm
  change ‖iteratedDeriv m (q * fun z : ℝ => q (-z)) x‖ ≤ _
  rw [iteratedDeriv_mul hpos hneg]
  calc
    ‖∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i q x *
          iteratedDeriv (m - i) (fun z : ℝ => q (-z)) x‖ ≤
        ∑ i ∈ Finset.range (m + 1),
          ‖(m.choose i : ℂ) * iteratedDeriv i q x *
            iteratedDeriv (m - i) (fun z : ℝ => q (-z)) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C * C) := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hmi : m - i ≤ m := Nat.sub_le _ _
      have hq_i := hqbound i (le_trans him hm) x
      have hq_neg : ‖iteratedDeriv (m - i) (fun z : ℝ => q (-z)) x‖ ≤ C := by
        have hqmi : ContDiff ℝ ((m - i : ℕ) : WithTop ℕ∞) q := by
          apply hq.of_le
          apply WithTop.coe_le_coe.mpr
          exact_mod_cast (le_trans hmi hm)
        rw [show iteratedDeriv (m - i) (fun z : ℝ => q (-z)) x =
            ((-1 : ℝ) ^ (m - i)) • iteratedDeriv (m - i) q ((-1 : ℝ) * x) by
              convert congrFun (iteratedDeriv_comp_const_smul hqmi (-1 : ℝ)) x using 1;
                ring_nf]
        rw [norm_smul, Real.norm_eq_abs]
        have hsign : |(-1 : ℝ) ^ (m - i)| = 1 := by
          rw [abs_pow]
          norm_num
        rw [hsign, one_mul]
        exact hqbound (m - i) (le_trans hmi hm) _
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hchoose : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
      calc
        ↑(m.choose i) * ‖iteratedDeriv i q x‖ *
            ‖iteratedDeriv (m - i) (fun z => q (-z)) x‖ ≤
            ↑(m.choose i) * C * C := by
              gcongr
        _ = (m.choose i : ℝ) * (C * C) := by ring
    _ ≤ (2 : ℝ) ^ m * C ^ 2 := by
      interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.choose] <;>
        ring_nf <;> exact le_rfl
theorem aux_leftBumpOneShort_thetaTildeFourier_contDiff
    (b : windowBasedBumpFunctions) :
    ContDiff ℝ 3 (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) := by
  let Theta : SchwartzMap ℝ ℂ :=
    (thetaTildeSchwartz b).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hTheta : (Theta : ℝ → ℂ) = fun x : ℝ =>
      (windowBasedBumpFunctions.thetaTilde b x : ℂ) := by
    funext x
    simp [Theta, thetaTildeSchwartz_apply, SchwartzMap.postcompCLM_apply]
  have hs : ContDiff ℝ 3 (FourierTransform.fourier Theta : ℝ → ℂ) :=
    (FourierTransform.fourier Theta).smooth 3
  rw [SchwartzMap.fourier_coe, hTheta] at hs
  exact hs
noncomputable def C_leftBumpOneShortOne (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 2 * C_inductPositiveTermsReductionWhitney n * C_thetaPrimitive 2 ^ 2 *
    C_thetaTOffcenter
noncomputable def C_leftBumpOneShortTwoAuxiliary : ℝ :=
  max (C_thetaPrimitive 2) (max (C_thetaDecay 2) (C_thetaDecay 3))
noncomputable def C_leftBumpOneShortTwo (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 4 * C_inductPositiveTermsReductionWhitney n * C_thetaTOffcenter *
    C_leftBumpOneShortTwoAuxiliary ^ 2
noncomputable def aux_leftBumpOneShortTwo_fourier
    (b : windowBasedBumpFunctions) : ℝ → ℂ :=
  FourierTransform.fourier
    (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))
noncomputable def aux_leftBumpOneShortTwo_amplitude
    (b : windowBasedBumpFunctions) (k : ℤ) : ℝ → ℂ :=
  fun xi =>
    2 * Real.pi * Complex.I * (xi : ℂ) * aux_leftBumpOneShortTwo_fourier b xi -
      ((2 : ℝ) ^ k : ℂ) * (xi : ℂ) * iteratedDeriv 1 (aux_leftBumpOneShortTwo_fourier b) xi
theorem aux_leftBumpOneShortTwo_auxiliary_nonneg :
    0 ≤ C_leftBumpOneShortTwoAuxiliary := by
  unfold C_leftBumpOneShortTwoAuxiliary
  exact le_max_of_le_left (by norm_num [C_thetaPrimitive, C_uniPair])
theorem aux_leftBumpOneShortTwo_auxiliary_pos :
    0 < C_leftBumpOneShortTwoAuxiliary := by
  unfold C_leftBumpOneShortTwoAuxiliary
  have hprim : 0 < C_thetaPrimitive 2 := by
    norm_num [C_thetaPrimitive, C_uniPair]
  exact hprim.trans_le (le_max_left _ _)
noncomputable def aux_leftBumpOneShortTwo_normalizer : ℝ :=
  16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter
theorem aux_leftBumpOneShortTwo_normalizer_pos :
    0 < aux_leftBumpOneShortTwo_normalizer := by
  unfold aux_leftBumpOneShortTwo_normalizer
  exact mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos aux_leftBumpOneShortTwo_auxiliary_pos))
    (by norm_num [C_thetaTOffcenter])
theorem aux_leftBumpOneShortTwo_tBump_eq_aux_T (phi : SchwartzMap ℝ ℝ) :
    (fun x : ℝ => tBumpSchwartz phi x) =
      Auto.aux_T (fun x : ℝ => phi x) := by
  funext x
  rw [tBumpSchwartz_apply]
  unfold Auto.aux_sd_T
    Auto.aux_T
    Auto.multiplicationOperatorX
  congr 1
theorem aux_leftBumpOneShortTwo_rescaled_bound
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (t u : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (hTformula : ∀ x : ℝ,
      Auto.aux_T (windowBasedBumpFunctions.phiFour b k) x =
        (2 : ℝ) ^ k *
          (Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
            (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
              (x - (2 : ℝ) ^ (-k)))) :
    |Auto.aux_bf_realRescaled t
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k)) u| ≤
      4 * C_leftBumpOneShortTwoAuxiliary *
        bracketBump (u - t * (2 : ℝ) ^ (-k)) ^ 2 := by
  let C : ℝ := C_leftBumpOneShortTwoAuxiliary
  let x : ℝ := u - t * (2 : ℝ) ^ (-k)
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr htpos.le
  have hp : 0 ≤ (2 : ℝ) ^ k := (zpow_pos (by norm_num) _).le
  have hpinv : 0 ≤ (2 : ℝ) ^ (-k) := (zpow_pos (by norm_num) _).le
  have hC : 0 ≤ C := aux_leftBumpOneShortTwo_auxiliary_nonneg
  have hprimle : C_thetaPrimitive 2 ≤ C := by
    dsimp [C, C_leftBumpOneShortTwoAuxiliary]
    exact le_max_left _ _
  have hthetale : C_thetaDecay 2 ≤ C := by
    dsimp [C, C_leftBumpOneShortTwoAuxiliary]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have harg : t⁻¹ * u - (2 : ℝ) ^ (-k) = t⁻¹ * x := by
    dsimp [x]
    field_simp [ne_of_gt htpos]
  have hbr : bracketBump (t⁻¹ * x) ≤ t * bracketBump x :=
    aux_leftBumpOneShort_bracket_inv_mul_le t x ht.1
  have hbrsq : bracketBump (t⁻¹ * x) ^ 2 ≤ (t * bracketBump x) ^ 2 :=
    pow_le_pow_left₀ (by rw [bracketBump]; positivity) hbr 2
  have htilde : |Auto.aux_T
      (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x)| ≤
      C * (t * bracketBump x) ^ 2 := by
    have hbase := (thetaPrimitive b 2 (by omega) (by norm_num [N_uniPair])).2.2.2
      (t⁻¹ * x)
    calc
      |Auto.aux_T
          (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x)| ≤
          C_thetaPrimitive 2 * bracketBump (t⁻¹ * x) ^ 2 := hbase
      _ ≤ C * bracketBump (t⁻¹ * x) ^ 2 :=
        mul_le_mul_of_nonneg_right hprimle (by positivity)
      _ ≤ C * (t * bracketBump x) ^ 2 :=
        mul_le_mul_of_nonneg_left hbrsq hC
  have htheta : |windowBasedBumpFunctions.theta b (t⁻¹ * x)| ≤
      C * (t * bracketBump x) ^ 2 := by
    have hbase := thetaDecay b 2 (by omega) (by omega) (t⁻¹ * x)
    calc
      |windowBasedBumpFunctions.theta b (t⁻¹ * x)| ≤
          C_thetaDecay 2 * bracketBump (t⁻¹ * x) ^ 2 := hbase
      _ ≤ C * bracketBump (t⁻¹ * x) ^ 2 :=
        mul_le_mul_of_nonneg_right hthetale (by positivity)
      _ ≤ C * (t * bracketBump x) ^ 2 :=
        mul_le_mul_of_nonneg_left hbrsq hC
  have hsum : |Auto.aux_T
      (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x) +
      (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b (t⁻¹ * x)| ≤
      (1 + (2 : ℝ) ^ (-k)) * (C * (t * bracketBump x) ^ 2) := by
    calc
      |Auto.aux_T
          (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x) +
          (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b (t⁻¹ * x)| ≤
          |Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x)| +
            |(2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b (t⁻¹ * x)| :=
        abs_add_le _ _
      _ = |Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x)| +
          (2 : ℝ) ^ (-k) * |windowBasedBumpFunctions.theta b (t⁻¹ * x)| := by
        rw [abs_mul, abs_of_nonneg hpinv]
      _ ≤ C * (t * bracketBump x) ^ 2 +
          (2 : ℝ) ^ (-k) * (C * (t * bracketBump x) ^ 2) := by
        gcongr
      _ = (1 + (2 : ℝ) ^ (-k)) * (C * (t * bracketBump x) ^ 2) := by ring
  have hcancel : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hpowhalf : (2 : ℝ) ^ k ≤ (1 / 2 : ℝ) := by
    calc
      (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hk
      _ = (1 / 2 : ℝ) := by norm_num [zpow_neg]
  have hpt : (2 : ℝ) ^ k * t ≤ 1 := by
    calc
      (2 : ℝ) ^ k * t ≤ (1 / 2 : ℝ) * t :=
        mul_le_mul_of_nonneg_right hpowhalf htpos.le
      _ ≤ 1 := by nlinarith [ht.2]
  have hcoeff : (2 : ℝ) ^ k * t + t ≤ 4 := by
    nlinarith [hpt, ht.2]
  change |t⁻¹ * Auto.aux_T
      (windowBasedBumpFunctions.phiFour b k) (t⁻¹ * u)| ≤
      4 * C * bracketBump x ^ 2
  rw [hTformula, harg, abs_mul, abs_of_nonneg htinv,
    abs_mul, abs_of_nonneg hp]
  calc
    t⁻¹ * ((2 : ℝ) ^ k *
        |Auto.aux_T
          (windowBasedBumpFunctions.thetaTilde b) (t⁻¹ * x) +
          (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b (t⁻¹ * x)|) ≤
        t⁻¹ * ((2 : ℝ) ^ k *
          ((1 + (2 : ℝ) ^ (-k)) * (C * (t * bracketBump x) ^ 2))) := by
      gcongr
    _ = ((2 : ℝ) ^ k * t + t) * C * bracketBump x ^ 2 := by
      have hfac : (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ (-k)) =
          (2 : ℝ) ^ k + 1 := by
        calc
          (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ (-k)) =
              (2 : ℝ) ^ k + (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) := by ring
          _ = (2 : ℝ) ^ k + 1 := by rw [hcancel]
      field_simp [ne_of_gt htpos]
      rw [hfac]
      ring
    _ ≤ 4 * C * bracketBump x ^ 2 := by
      have hB : 0 ≤ bracketBump x ^ 2 := by positivity
      have hmain : ((2 : ℝ) ^ k * t + t) * (C * bracketBump x ^ 2) ≤
          4 * (C * bracketBump x ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hC hB)
      simpa [mul_assoc] using hmain
theorem aux_leftBumpOneShortTwo_integrand_bound
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) (v : RealPlane)
    (hTformula : ∀ x : ℝ,
      Auto.aux_T (windowBasedBumpFunctions.phiFour b k) x =
        (2 : ℝ) ^ k *
          (Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
            (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
              (x - (2 : ℝ) ^ (-k)))) :
    |Auto.aux_bf_realRescaled t
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k)) v.1 *
      Auto.aux_bf_realRescaled t
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| ≤
      (4 * C_leftBumpOneShortTwoAuxiliary) ^ 2 *
        (bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 *
          bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr htpos.le
  have htinvle : t⁻¹ ≤ 1 := (inv_le_one₀ htpos).2 ht.1
  have h0 := aux_leftBumpOneShortTwo_rescaled_bound b k hk t v.1 ht hTformula
  have h1 := aux_leftBumpOneShortTwo_rescaled_bound b k hk t v.2 ht hTformula
  have hA : 0 ≤ 4 * C_leftBumpOneShortTwoAuxiliary :=
    mul_nonneg (by norm_num) aux_leftBumpOneShortTwo_auxiliary_nonneg
  have hB0 : 0 ≤ bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg htinv]
  calc
    |Auto.aux_bf_realRescaled t
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k)) v.1| *
        |Auto.aux_bf_realRescaled t
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k)) v.2| * t⁻¹ ≤
        ((4 * C_leftBumpOneShortTwoAuxiliary) *
          bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2) *
          ((4 * C_leftBumpOneShortTwoAuxiliary) *
            bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) * t⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ htinv
          exact mul_le_mul h0 h1 (abs_nonneg _) (mul_nonneg hA hB0)
    _ ≤ ((4 * C_leftBumpOneShortTwoAuxiliary) *
          bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2) *
          ((4 * C_leftBumpOneShortTwoAuxiliary) *
            bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) * 1 := by
          apply mul_le_mul_of_nonneg_left htinvle
          positivity
    _ = (4 * C_leftBumpOneShortTwoAuxiliary) ^ 2 *
        (bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 *
          bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2) := by ring
theorem aux_leftBumpOneShortTwo_kernel_decay
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (v : RealPlane)
    (hTformula : ∀ x : ℝ,
      Auto.aux_T (windowBasedBumpFunctions.phiFour b k) x =
        (2 : ℝ) ^ k *
          (Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
            (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
              (x - (2 : ℝ) ^ (-k)))) :
    |Real.rpow 2 ((k : ℝ) / 2) *
      integralFctKernel
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k))
        (WithLp.toLp 2 ![v.1, v.2])| ≤
      (16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  let A : ℝ := 4 * C_leftBumpOneShortTwoAuxiliary
  let B : ℝ → ℝ := fun t =>
    bracketBump (v.1 - t * (2 : ℝ) ^ (-k)) ^ 2 *
      bracketBump (v.2 - t * (2 : ℝ) ^ (-k)) ^ 2
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
  have hBcont : Continuous B := by
    dsimp [B]
    have h0 : Continuous (fun t : ℝ =>
        1 + |v.1 - t * (2 : ℝ) ^ (-k)|) := by fun_prop
    have h1 : Continuous (fun t : ℝ =>
        1 + |v.2 - t * (2 : ℝ) ^ (-k)|) := by fun_prop
    have h0ne : ∀ t : ℝ, 1 + |v.1 - t * (2 : ℝ) ^ (-k)| ≠ 0 := by
      intro t
      positivity
    have h1ne : ∀ t : ℝ, 1 + |v.2 - t * (2 : ℝ) ^ (-k)| ≠ 0 := by
      intro t
      positivity
    change Continuous (fun t : ℝ =>
      (1 + |v.1 - t * (2 : ℝ) ^ (-k)|)⁻¹ ^ 2 *
        (1 + |v.2 - t * (2 : ℝ) ^ (-k)|)⁻¹ ^ 2)
    exact ((h0.inv₀ h0ne).pow 2).mul ((h1.inv₀ h1ne).pow 2)
  have hBint : IntegrableOn B (Set.Icc (1 : ℝ) 2) := hBcont.integrableOn_Icc
  have hint : ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
      |Auto.aux_bf_realRescaled t
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k)) v.1 *
        Auto.aux_bf_realRescaled t
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| ≤
      A ^ 2 * ∫ t : ℝ in Set.Icc (1 : ℝ) 2, B t := by
    calc
      ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
          |Auto.aux_bf_realRescaled t
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k)) v.1 *
            Auto.aux_bf_realRescaled t
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| ≤
          ∫ t : ℝ in Set.Icc (1 : ℝ) 2, A ^ 2 * B t := by
            apply MeasureTheory.setIntegral_mono_of_nonneg
            · intro t ht
              exact abs_nonneg _
            · intro t ht
              simpa only [A, B] using
                aux_leftBumpOneShortTwo_integrand_bound b k hk t ht v hTformula
            · exact hBint.const_mul _
      _ = A ^ 2 * ∫ t : ℝ in Set.Icc (1 : ℝ) 2, B t := by
        rw [integral_const_mul]
  have hc : 0 ≤ Real.rpow 2 ((k : ℝ) / 2) :=
    Real.rpow_nonneg (by norm_num) _
  have hoff := thetaTOffcenter k hk v.1 v.2
  change |Real.rpow 2 ((k : ℝ) / 2) *
      ∫ t : ℝ in Set.Icc 1 2,
        Auto.aux_bf_realRescaled t
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k)) v.1 *
        Auto.aux_bf_realRescaled t
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| ≤ _
  calc
    |Real.rpow 2 ((k : ℝ) / 2) *
        ∫ t : ℝ in Set.Icc 1 2,
          Auto.aux_bf_realRescaled t
            (Auto.aux_T
              (windowBasedBumpFunctions.phiFour b k)) v.1 *
          Auto.aux_bf_realRescaled t
            (Auto.aux_T
              (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| =
        Real.rpow 2 ((k : ℝ) / 2) *
          |∫ t : ℝ in Set.Icc 1 2,
            Auto.aux_bf_realRescaled t
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k)) v.1 *
            Auto.aux_bf_realRescaled t
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| := by
              rw [abs_mul, abs_of_nonneg hc]
    _ ≤ Real.rpow 2 ((k : ℝ) / 2) *
        ∫ t : ℝ in Set.Icc 1 2,
          |Auto.aux_bf_realRescaled t
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k)) v.1 *
            Auto.aux_bf_realRescaled t
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k)) v.2 * t⁻¹| := by
              exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc
    _ ≤ Real.rpow 2 ((k : ℝ) / 2) *
        (A ^ 2 * ∫ t : ℝ in Set.Icc 1 2, B t) := by
          exact mul_le_mul_of_nonneg_left hint hc
    _ = 16 * C_leftBumpOneShortTwoAuxiliary ^ 2 *
        (Real.rpow 2 ((k : ℝ) / 2) *
          ∫ t : ℝ in Set.Icc 1 2, B t) := by
          dsimp [A]
          ring
    _ ≤ 16 * C_leftBumpOneShortTwoAuxiliary ^ 2 *
        (C_thetaTOffcenter *
          (Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
              Real.rpow (bracketBump v.2) (3 / 2 : ℝ) +
            Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left
          · simpa only [B] using hoff
          · positivity
    _ ≤ 16 * C_leftBumpOneShortTwoAuxiliary ^ 2 *
        (C_thetaTOffcenter * ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)) := by
          apply mul_le_mul_of_nonneg_left
          · exact aux_leftBumpOneShort_offcenter_rhs_le_whitney v
          positivity
    _ = (16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by ring
theorem aux_leftBumpOneShortTwo_normalized_decay
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (v : RealPlane)
    (hTformula : ∀ x : ℝ,
      Auto.aux_T (windowBasedBumpFunctions.phiFour b k) x =
        (2 : ℝ) ^ k *
          (Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
            (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
              (x - (2 : ℝ) ^ (-k)))) :
    |(aux_leftBumpOneShortTwo_normalizer)⁻¹ *
      Real.rpow 2 ((k : ℝ) / 2) *
      integralFctKernel
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k))
        (WithLp.toLp 2 ![v.1, v.2])| ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  let D : ℝ := aux_leftBumpOneShortTwo_normalizer
  let S : ℝ := ∑ u : Fin 2,
    scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)
  have hD : 0 < D := aux_leftBumpOneShortTwo_normalizer_pos
  have hraw : |Real.rpow 2 ((k : ℝ) / 2) *
      integralFctKernel
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k))
        (WithLp.toLp 2 ![v.1, v.2])| ≤ D * S := by
    dsimp [D, S, aux_leftBumpOneShortTwo_normalizer]
    exact aux_leftBumpOneShortTwo_kernel_decay b k hk v hTformula
  change |D⁻¹ * Real.rpow 2 ((k : ℝ) / 2) *
      integralFctKernel
        (Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k))
        (WithLp.toLp 2 ![v.1, v.2])| ≤ S
  calc
    |D⁻¹ * Real.rpow 2 ((k : ℝ) / 2) *
        integralFctKernel
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k))
          (WithLp.toLp 2 ![v.1, v.2])| =
        |D⁻¹ * (Real.rpow 2 ((k : ℝ) / 2) *
          integralFctKernel
            (Auto.aux_T
              (windowBasedBumpFunctions.phiFour b k))
            (WithLp.toLp 2 ![v.1, v.2]))| := by
      rw [mul_assoc]
    _ = D⁻¹ * |Real.rpow 2 ((k : ℝ) / 2) *
        integralFctKernel
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k))
          (WithLp.toLp 2 ![v.1, v.2])| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hD)]
    _ ≤ D⁻¹ * (D * S) :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hD.le)
    _ = S := by field_simp [ne_of_gt hD]
theorem aux_leftBumpOneShortTwo_tPhiFourSchwartz_support
    (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (tBumpSchwartz (phiFourSchwartz b k) x : ℂ))) ⊆
        Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
  intro xi hxi
  have heq : (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x) =
      Auto.aux_T
        (windowBasedBumpFunctions.phiFour b k) := by
    rw [aux_leftBumpOneShortTwo_tBump_eq_aux_T]
    congr 1
  have hraw : xi ∈ Function.support (FourierTransform.fourier
      (fun x : ℝ =>
        ((Auto.aux_T
          (fun y : ℝ => (windowBasedBumpFunctions.phiFour b k y : ℝ)) x : ℝ) : ℂ))) := by
    simpa only [heq] using hxi
  exact (thetaPrimitive b 2 (by omega) (by norm_num [N_uniPair])).1.2
    ((phiFourSupport b k).2 hraw)
noncomputable def aux_leftBumpOneShortTwo_whitneyData
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (hTformula : ∀ x : ℝ,
      Auto.aux_T (windowBasedBumpFunctions.phiFour b k) x =
        (2 : ℝ) ^ k *
          (Auto.aux_T
            (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
            (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
              (x - (2 : ℝ) ^ (-k))))
    (hnonzero : (fun v : RealPlane =>
      (aux_leftBumpOneShortTwo_normalizer)⁻¹ *
        Real.rpow 2 ((k : ℝ) / 2) *
        integralFctKernel
          (Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k))
          (WithLp.toLp 2 ![v.1, v.2])) ≠ 0)
    (hdiag : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ => aux_planeFourier
          (fun v : RealPlane =>
            (aux_leftBumpOneShortTwo_normalizer)⁻¹ *
              Real.rpow 2 ((k : ℝ) / 2) *
              integralFctKernel
                (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x)
                (WithLp.toLp 2 ![v.1, v.2]))
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1) :
    WhitneyKernelData := by
  let psi : SchwartzMap ℝ ℝ := tBumpSchwartz (phiFourSchwartz b k)
  let c : ℝ := (aux_leftBumpOneShortTwo_normalizer)⁻¹ *
    Real.rpow 2 ((k : ℝ) / 2)
  have hann : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
    dsimp [psi]
    exact aux_leftBumpOneShortTwo_tPhiFourSchwartz_support b k
  have hband : Function.support (FourierTransform.fourier
      (fun x : ℝ => (psi x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1 := by
    intro xi hxi
    have heq : (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x) =
        Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k) := by
      rw [aux_leftBumpOneShortTwo_tBump_eq_aux_T]
      congr 1
    have hraw : xi ∈ Function.support (FourierTransform.fourier
        (fun x : ℝ =>
          ((Auto.aux_T
            (fun y : ℝ => (windowBasedBumpFunctions.phiFour b k y : ℝ)) x : ℝ) : ℂ))) := by
      simpa only [psi, heq] using hxi
    simpa [aux_frequencyAnnulus] using (phiFourSupport b k).2 hraw
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg
      (inv_nonneg.mpr aux_leftBumpOneShortTwo_normalizer_pos.le)
      (Real.rpow_nonneg (by norm_num) _)
  have hfourier : Function.support (aux_planeFourier
      (fun v : RealPlane => c * integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2]))) ⊆
      {v : EuclideanSpace ℝ (Fin 2) |
        v 0 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
        v 1 ∈ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)} :=
    aux_leftBumpOneShort_integralFct_plane_fourier_support_smul psi hband c
  have hdecay : ∀ v : RealPlane,
      |c * integralFctKernel (fun x : ℝ => psi x)
        (WithLp.toLp 2 ![v.1, v.2])| ≤
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
    intro v
    have heq : (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x) =
        Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k) := by
      rw [aux_leftBumpOneShortTwo_tBump_eq_aux_T]
      congr 1
    simpa only [c, psi, heq] using
      aux_leftBumpOneShortTwo_normalized_decay b k hk v hTformula
  apply aux_leftBumpOneShort_integralFctWhitneyData psi hann hband c hc
  · have heq : (fun x : ℝ => tBumpSchwartz (phiFourSchwartz b k) x) =
        Auto.aux_T
          (windowBasedBumpFunctions.phiFour b k) := by
        rw [aux_leftBumpOneShortTwo_tBump_eq_aux_T]
        congr 1
    simpa only [c, psi, heq] using hnonzero
  · exact hfourier
  · simpa only [c, psi] using hdiag
  · exact hdecay
noncomputable def C_leftBumpOneLong (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 6 * C_inductPositiveTermsReductionWhitney n * C_thetaPrimitive 2 ^ 2
theorem aux_leftBumpOneLong_bracket_pos (x : ℝ) : 0 < bracketBump x := by
  rw [bracketBump]
  positivity
theorem aux_leftBumpOneLong_bracket_le_one (x : ℝ) : bracketBump x ≤ 1 := by
  rw [bracketBump]
  exact (inv_le_one₀ (by positivity)).2 (by linarith [abs_nonneg x])
theorem aux_leftBumpOneLong_bracket_mul_le (x y : ℝ) :
    bracketBump x * bracketBump y ≤ bracketBump (x - y) := by
  rw [bracketBump, bracketBump, bracketBump]
  have h : 1 + |x - y| ≤ (1 + |x|) * (1 + |y|) := by
    calc
      1 + |x - y| ≤ 1 + (|x| + |y|) := by
        gcongr
        simpa using (abs_sub_le x 0 y)
      _ ≤ (1 + |x|) * (1 + |y|) := by nlinarith [abs_nonneg x, abs_nonneg y]
  have hp : 0 < 1 + |x - y| := by positivity
  rw [← one_div, ← one_div, ← one_div]
  have h' := one_div_le_one_div_of_le hp h
  simpa [one_div, div_eq_mul_inv, mul_comm] using h'
theorem aux_leftBumpOneLong_bracket_sq_mul_le_three_halves (x y : ℝ) :
    bracketBump x ^ 2 * bracketBump y ^ 2 ≤
      Real.rpow (bracketBump (x - y)) (3 / 2 : ℝ) := by
  have hmul := aux_leftBumpOneLong_bracket_mul_le x y
  have hx : 0 ≤ bracketBump x := (aux_leftBumpOneLong_bracket_pos x).le
  have hy : 0 ≤ bracketBump y := (aux_leftBumpOneLong_bracket_pos y).le
  have hxy : 0 ≤ bracketBump x * bracketBump y := mul_nonneg hx hy
  have hsq : (bracketBump x * bracketBump y) ^ 2 ≤ bracketBump (x - y) ^ 2 :=
    pow_le_pow_left₀ hxy hmul 2
  calc
    bracketBump x ^ 2 * bracketBump y ^ 2 =
        (bracketBump x * bracketBump y) ^ 2 := by ring
    _ ≤ bracketBump (x - y) ^ 2 := hsq
    _ ≤ Real.rpow (bracketBump (x - y)) (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (aux_leftBumpOneLong_bracket_pos _)
        (aux_leftBumpOneLong_bracket_le_one _) (by norm_num)
theorem aux_leftBumpOneLong_bracket_sq_le_three_halves (x : ℝ) :
    bracketBump x ^ 2 ≤ Real.rpow (bracketBump x) (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (aux_leftBumpOneLong_bracket_pos x)
    (aux_leftBumpOneLong_bracket_le_one x) (by norm_num)
theorem aux_leftBumpOneLong_bracket_shift_large_raw (R u : ℝ) (hR : 2 ≤ R)
    (hu : R / 2 ≤ |u - R|) :
    bracketBump (u - R) ≤ 3 * bracketBump u := by
  have hRpos : 0 < R := by linarith
  have habs : |u| ≤ |u - R| + R := by
    calc
      |u| = |(u - R) + R| := by congr 1; ring
      _ ≤ |u - R| + |R| := abs_add_le _ _
      _ = |u - R| + R := by rw [abs_of_pos hRpos]
  have hshift : |u| ≤ 3 * |u - R| := by nlinarith
  have htri : 1 + |u| ≤ 3 * (1 + |u - R|) := by
    nlinarith [abs_nonneg (u - R)]
  rw [bracketBump, bracketBump]
  calc
    (1 + |u - R|)⁻¹ = 1 / (1 + |u - R|) := by rw [one_div]
    _ ≤ 3 / (1 + |u|) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using htri)
    _ = 3 * (1 + |u|)⁻¹ := by rw [div_eq_mul_inv]
theorem aux_leftBumpOneLong_bracket_shift_large (R u : ℝ) (hR : 2 ≤ R)
    (hu : R / 2 ≤ |u - R|) :
    bracketBump (u - R) ^ 2 ≤
      Real.rpow 3 (3 / 2 : ℝ) * Real.rpow (bracketBump u) (3 / 2 : ℝ) := by
  have hraw := aux_leftBumpOneLong_bracket_shift_large_raw R u hR hu
  calc
    bracketBump (u - R) ^ 2 ≤
        Real.rpow (bracketBump (u - R)) (3 / 2 : ℝ) :=
      aux_leftBumpOneLong_bracket_sq_le_three_halves _
    _ ≤ Real.rpow (3 * bracketBump u) (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (aux_leftBumpOneLong_bracket_pos _).le hraw (by norm_num)
    _ = Real.rpow 3 (3 / 2 : ℝ) *
        Real.rpow (bracketBump u) (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) (aux_leftBumpOneLong_bracket_pos _).le
theorem aux_leftBumpOneLong_bracket_shift_scale_raw (R v : ℝ) (hR : 2 ≤ R) :
    bracketBump (v - R) ≤ ((3 / 2 : ℝ) * R) * bracketBump v := by
  have hRpos : 0 < R := by linarith
  have habs : |v| ≤ |v - R| + R := by
    calc
      |v| = |(v - R) + R| := by congr 1; ring
      _ ≤ |v - R| + |R| := abs_add_le _ _
      _ = |v - R| + R := by rw [abs_of_pos hRpos]
  have htri : 1 + |v| ≤ ((3 / 2 : ℝ) * R) * (1 + |v - R|) := by
    nlinarith [abs_nonneg (v - R)]
  rw [bracketBump, bracketBump]
  calc
    (1 + |v - R|)⁻¹ = 1 / (1 + |v - R|) := by rw [one_div]
    _ ≤ ((3 / 2 : ℝ) * R) / (1 + |v|) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using htri)
    _ = ((3 / 2 : ℝ) * R) * (1 + |v|)⁻¹ := by rw [div_eq_mul_inv]
theorem aux_leftBumpOneLong_bracket_shift_scale (R v : ℝ) (hR : 2 ≤ R) :
    Real.rpow R (-(3 / 2 : ℝ)) * bracketBump (v - R) ^ 2 ≤
      Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) *
        Real.rpow (bracketBump v) (3 / 2 : ℝ) := by
  have hRpos : 0 < R := by linarith
  have hraw := aux_leftBumpOneLong_bracket_shift_scale_raw R v hR
  have hpow : Real.rpow (bracketBump (v - R)) (3 / 2 : ℝ) ≤
      Real.rpow (((3 / 2 : ℝ) * R) * bracketBump v) (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (aux_leftBumpOneLong_bracket_pos _).le hraw (by norm_num)
  have hcoef : 0 ≤ Real.rpow R (-(3 / 2 : ℝ)) := Real.rpow_nonneg hRpos.le _
  calc
    Real.rpow R (-(3 / 2 : ℝ)) * bracketBump (v - R) ^ 2 ≤
        Real.rpow R (-(3 / 2 : ℝ)) *
          Real.rpow (bracketBump (v - R)) (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (aux_leftBumpOneLong_bracket_sq_le_three_halves _) hcoef
    _ ≤ Real.rpow R (-(3 / 2 : ℝ)) *
          Real.rpow (((3 / 2 : ℝ) * R) * bracketBump v) (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hcoef
    _ = Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) *
        Real.rpow (bracketBump v) (3 / 2 : ℝ) := by
      have hsplit1 : Real.rpow (((3 / 2 : ℝ) * R) * bracketBump v) (3 / 2 : ℝ) =
          Real.rpow ((3 / 2 : ℝ) * R) (3 / 2 : ℝ) *
            Real.rpow (bracketBump v) (3 / 2 : ℝ) :=
        Real.mul_rpow (mul_nonneg (by norm_num) hRpos.le)
          (aux_leftBumpOneLong_bracket_pos _).le
      have hsplit2 : Real.rpow ((3 / 2 : ℝ) * R) (3 / 2 : ℝ) =
          Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) * Real.rpow R (3 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) hRpos.le
      have hneg : Real.rpow R (-(3 / 2 : ℝ)) =
          (Real.rpow R (3 / 2 : ℝ))⁻¹ :=
        Real.rpow_neg hRpos.le (3 / 2 : ℝ)
      rw [hsplit1, hsplit2, hneg]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hRpos (3 / 2 : ℝ))]
theorem aux_leftBumpOneLong_scale_to_bracket (R c v : ℝ) (hR : 0 < R)
    (hc : 0 < c) (h : 1 + |v| ≤ c * R) :
    Real.rpow R (-(3 / 2 : ℝ)) ≤
      Real.rpow c (3 / 2 : ℝ) * Real.rpow (bracketBump v) (3 / 2 : ℝ) := by
  have hbase : R⁻¹ ≤ c * bracketBump v := by
    change R⁻¹ ≤ c / (1 + |v|)
    rw [le_div_iff₀ (by positivity)]
    calc
      R⁻¹ * (1 + |v|) ≤ R⁻¹ * (c * R) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
      _ = c := by field_simp [hR.ne']
  calc
    Real.rpow R (-(3 / 2 : ℝ)) = Real.rpow R⁻¹ (3 / 2 : ℝ) :=
      Real.rpow_neg_eq_inv_rpow R _
    _ ≤ Real.rpow (c * bracketBump v) (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hR.le) hbase (by norm_num)
    _ = Real.rpow c (3 / 2 : ℝ) *
        Real.rpow (bracketBump v) (3 / 2 : ℝ) :=
      Real.mul_rpow hc.le (aux_leftBumpOneLong_bracket_pos v).le
theorem aux_leftBumpOneLong_rpow_three_halves_le (q : ℝ) (hq : 0 < q)
    (hroot : Real.sqrt q ≤ 3) :
    Real.rpow q (3 / 2 : ℝ) ≤ 3 * q := by
  calc
    Real.rpow q (3 / 2 : ℝ) = Real.rpow q (1 / 2 : ℝ) * q := by
      convert Real.rpow_add hq (1 / 2 : ℝ) 1 using 1 <;> norm_num
    _ = Real.sqrt q * q := by
      exact congrArg (fun z : ℝ => z * q) (Real.sqrt_eq_rpow q).symm
    _ ≤ 3 * q := by gcongr
theorem aux_leftBumpOneLong_rpow_nine_halves_le_sixteen :
    Real.rpow (9 / 2 : ℝ) (3 / 2 : ℝ) ≤ 16 := by
  have hsqrt : Real.sqrt (9 / 2 : ℝ) ≤ 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 2),
      Real.sqrt_nonneg (9 / 2 : ℝ)]
  calc
    Real.rpow (9 / 2 : ℝ) (3 / 2 : ℝ) ≤ 3 * (9 / 2 : ℝ) :=
      aux_leftBumpOneLong_rpow_three_halves_le _ (by norm_num) hsqrt
    _ ≤ 16 := by norm_num
theorem aux_leftBumpOneLong_rpow_seven_halves_le_sixteen :
    Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) ≤ 16 := by
  have hsqrt : Real.sqrt (7 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2),
      Real.sqrt_nonneg (7 / 2 : ℝ)]
  calc
    Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) ≤ 3 * (7 / 2 : ℝ) :=
      aux_leftBumpOneLong_rpow_three_halves_le _ (by norm_num)
        (hsqrt.trans (by norm_num))
    _ ≤ 16 := by norm_num
theorem aux_leftBumpOneLong_shifted_bracket_decay (R u v : ℝ) (hR : 2 ≤ R) :
    Real.rpow R (-(3 / 2 : ℝ)) *
        (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
      16 * (Real.rpow (bracketBump u) (3 / 2 : ℝ) *
          Real.rpow (bracketBump v) (3 / 2 : ℝ) +
        Real.rpow (bracketBump (u + v)) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (u - v)) (3 / 2 : ℝ)) := by
  have hRpos : 0 < R := by linarith
  let A : ℝ := Real.rpow (bracketBump u) (3 / 2 : ℝ) *
    Real.rpow (bracketBump v) (3 / 2 : ℝ)
  let B : ℝ := Real.rpow (bracketBump (u + v)) (3 / 2 : ℝ) *
    Real.rpow (bracketBump (u - v)) (3 / 2 : ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos u).le _)
      (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos v).le _)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos (u + v)).le _)
      (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos (u - v)).le _)
  by_cases hu : R / 2 ≤ |u - R|
  · have hlarge := aux_leftBumpOneLong_bracket_shift_large R u hR hu
    have hscale := aux_leftBumpOneLong_bracket_shift_scale R v hR
    have hcoef : Real.rpow 3 (3 / 2 : ℝ) *
        Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) ≤ 16 := by
      calc
        Real.rpow 3 (3 / 2 : ℝ) * Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) =
            Real.rpow (9 / 2 : ℝ) (3 / 2 : ℝ) := by
              have hmul : Real.rpow ((3 : ℝ) * (3 / 2 : ℝ)) (3 / 2 : ℝ) =
                  Real.rpow 3 (3 / 2 : ℝ) *
                    Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) :=
                Real.mul_rpow (by norm_num) (by norm_num)
              rw [← hmul]
              norm_num
        _ ≤ 16 := aux_leftBumpOneLong_rpow_nine_halves_le_sixteen
    have hprod : Real.rpow R (-(3 / 2 : ℝ)) *
        (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
        (Real.rpow 3 (3 / 2 : ℝ) *
          Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ)) * A := by
      calc
        Real.rpow R (-(3 / 2 : ℝ)) *
            (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) =
            (bracketBump (u - R) ^ 2) *
              (Real.rpow R (-(3 / 2 : ℝ)) * bracketBump (v - R) ^ 2) := by ring
        _ ≤ (Real.rpow 3 (3 / 2 : ℝ) *
              Real.rpow (bracketBump u) (3 / 2 : ℝ)) *
            (Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) *
              Real.rpow (bracketBump v) (3 / 2 : ℝ)) := by
              exact mul_le_mul hlarge hscale
                (mul_nonneg (Real.rpow_nonneg hRpos.le _) (sq_nonneg _))
                (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                  (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos u).le _))
        _ = (Real.rpow 3 (3 / 2 : ℝ) *
              Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ)) * A := by
              dsimp [A]
              ring
    calc
      Real.rpow R (-(3 / 2 : ℝ)) *
          (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
          (Real.rpow 3 (3 / 2 : ℝ) *
            Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ)) * A := hprod
      _ ≤ 16 * A := mul_le_mul_of_nonneg_right hcoef hA
      _ ≤ 16 * (A + B) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by norm_num)
  · have hu' : |u - R| < R / 2 := lt_of_not_ge hu
    by_cases hv : R / 2 ≤ |v - R|
    · have hvlarge := aux_leftBumpOneLong_bracket_shift_large R v hR hv
      have huscale := aux_leftBumpOneLong_bracket_shift_scale R u hR
      have hcoef : Real.rpow 3 (3 / 2 : ℝ) *
          Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) ≤ 16 := by
        calc
          Real.rpow 3 (3 / 2 : ℝ) * Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) =
              Real.rpow (9 / 2 : ℝ) (3 / 2 : ℝ) := by
                have hmul : Real.rpow ((3 : ℝ) * (3 / 2 : ℝ)) (3 / 2 : ℝ) =
                    Real.rpow 3 (3 / 2 : ℝ) *
                      Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) :=
                  Real.mul_rpow (by norm_num) (by norm_num)
                rw [← hmul]
                norm_num
        _ ≤ 16 := aux_leftBumpOneLong_rpow_nine_halves_le_sixteen
      have hprod : Real.rpow R (-(3 / 2 : ℝ)) *
          (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
          (Real.rpow 3 (3 / 2 : ℝ) *
            Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ)) * A := by
        calc
          Real.rpow R (-(3 / 2 : ℝ)) *
              (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) =
              (Real.rpow R (-(3 / 2 : ℝ)) * bracketBump (u - R) ^ 2) *
                bracketBump (v - R) ^ 2 := by ring
          _ ≤ (Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ) *
                Real.rpow (bracketBump u) (3 / 2 : ℝ)) *
              (Real.rpow 3 (3 / 2 : ℝ) *
                Real.rpow (bracketBump v) (3 / 2 : ℝ)) := by
                exact mul_le_mul huscale hvlarge
                  (sq_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                    (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos u).le _))
          _ = (Real.rpow 3 (3 / 2 : ℝ) *
                Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ)) * A := by
                dsimp [A]
                ring
      calc
        Real.rpow R (-(3 / 2 : ℝ)) *
            (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
            (Real.rpow 3 (3 / 2 : ℝ) *
              Real.rpow (3 / 2 : ℝ) (3 / 2 : ℝ)) * A := hprod
        _ ≤ 16 * A := mul_le_mul_of_nonneg_right hcoef hA
        _ ≤ 16 * (A + B) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by norm_num)
    · have hv' : |v - R| < R / 2 := lt_of_not_ge hv
      have hsum : 1 + |u + v| ≤ (7 / 2 : ℝ) * R := by
        have habs : |u + v| ≤ |u - R| + |v - R| + 2 * R := by
          calc
            |u + v| = |(u - R) + (v - R) + (R + R)| := by congr 1; ring
            _ ≤ |(u - R) + (v - R)| + |R + R| := abs_add_le _ _
            _ ≤ (|u - R| + |v - R|) + |R + R| := by
              gcongr
              exact abs_add_le _ _
            _ = |u - R| + |v - R| + 2 * R := by
              have hRR : |R + R| = 2 * R := by
                rw [abs_of_nonneg (by linarith [hRpos])]
                ring
              rw [hRR]
        nlinarith
      have hscale := aux_leftBumpOneLong_scale_to_bracket R (7 / 2 : ℝ) (u + v)
        hRpos (by norm_num) hsum
      have hproduct : bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2 ≤
          Real.rpow (bracketBump (u - v)) (3 / 2 : ℝ) := by
        convert aux_leftBumpOneLong_bracket_sq_mul_le_three_halves (u - R) (v - R)
          using 1; ring_nf
      have hcoef := aux_leftBumpOneLong_rpow_seven_halves_le_sixteen
      have hprod : Real.rpow R (-(3 / 2 : ℝ)) *
          (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
          Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) * B := by
        calc
          Real.rpow R (-(3 / 2 : ℝ)) *
              (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
              Real.rpow R (-(3 / 2 : ℝ)) *
                Real.rpow (bracketBump (u - v)) (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hproduct (Real.rpow_nonneg hRpos.le _)
          _ ≤ (Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) *
                Real.rpow (bracketBump (u + v)) (3 / 2 : ℝ)) *
              Real.rpow (bracketBump (u - v)) (3 / 2 : ℝ) := by
              exact mul_le_mul_of_nonneg_right hscale
                (Real.rpow_nonneg (aux_leftBumpOneLong_bracket_pos (u - v)).le _)
          _ = Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) * B := by
              dsimp [B]
              ring
      calc
        Real.rpow R (-(3 / 2 : ℝ)) *
            (bracketBump (u - R) ^ 2 * bracketBump (v - R) ^ 2) ≤
            Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) * B := hprod
        _ ≤ 16 * B := mul_le_mul_of_nonneg_right hcoef hB
        _ ≤ 16 * (A + B) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by norm_num)
theorem aux_leftBumpOneLong_phiFour_plane_formula (b : windowBasedBumpFunctions)
    (k : ℤ) (c z : ℝ) :
    aux_planeFourier (fun v => c * tensorSquare (phiFourSchwartz b k) v)
      (WithLp.toLp 2 ![z, -z]) =
      (c : ℂ) * (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) z *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-z) := by
  have hfun : (fun x : ℝ => (phiFourSchwartz b k x : ℂ)) =
      fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ) := by
    funext x
    rw [phiFourSchwartz_apply]
  have htensor (f : ℝ → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
      aux_planeFourier (tensorSquare f) xi =
        FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 1) := by
    unfold aux_planeFourier tensorSquare
    simpa using aux_fourier_tensor_two_eq f f xi
  rw [aux_leftBumpOneShort_planeFourier_const_mul, htensor, hfun]
  change (c : ℂ) *
      (FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) z *
      FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) (-z)) = _
  rw [phiFour_fourier_pair_eq]
  ring
theorem aux_leftBumpOneLong_phiFour_support (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (phiFourSchwartz b k x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) := by
  intro xi hxi
  have h := aux_leftBumpOneShort_phiFourSchwartz_support b k hxi
  unfold Auto.aux_annulusOne at h ⊢
  constructor <;> nlinarith [h.1, h.2]
theorem aux_leftBumpOneLong_diagonal_bound (b : windowBasedBumpFunctions)
    (k : ℤ) (c : ℝ)
    (hscalar : |c * (2 : ℝ) ^ (2 * k)| *
        (4 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2) ≤ 1)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier
        (fun v => c * tensorSquare (phiFourSchwartz b k) v)
        (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1 := by
  let H : ℝ → ℂ := FourierTransform.fourier
    (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))
  let B : ℝ := (2 : ℝ) ^ 14 * C_uniPair
  have hB : 0 ≤ B := by
    dsimp [B]
    norm_num [C_uniPair]
  have hbound : ∀ q : ℕ, q ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv q H x‖ ≤ B := by
    intro q hq x
    dsimp [H, B]
    exact thetaTildeFourier_deriv_bound b q (le_trans hq (by norm_num)) x
  have hformula :
      (fun z : ℝ => aux_planeFourier
        (fun v => c * tensorSquare (phiFourSchwartz b k) v)
        (WithLp.toLp 2 ![z, -z])) =
      fun z => ((c * (2 : ℝ) ^ (2 * k) : ℝ) : ℂ) * (H z * H (-z)) := by
    funext z
    rw [aux_leftBumpOneLong_phiFour_plane_formula]
    dsimp [H]
    push_cast
    ring
  rw [hformula, iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real]
  have hprod := aux_leftBumpOneShort_pair_deriv_bound H
    ((aux_leftBumpOneShort_thetaTildeFourier_contDiff b).of_le (by norm_num)) B hB hbound m
    (by omega) xi
  have hprod' : ‖iteratedDeriv m (fun z : ℝ => H z * H (-z)) xi‖ ≤
      4 * B ^ 2 := by
    calc
      ‖iteratedDeriv m (fun z : ℝ => H z * H (-z)) xi‖ ≤ (2 : ℝ) ^ m * B ^ 2 :=
        hprod
      _ ≤ 4 * B ^ 2 := by
        interval_cases m <;> nlinarith [sq_nonneg B]
  calc
    |c * (2 : ℝ) ^ (2 * k)| *
        ‖iteratedDeriv m (fun z : ℝ => H z * H (-z)) xi‖ ≤
        |c * (2 : ℝ) ^ (2 * k)| * (4 * B ^ 2) :=
      mul_le_mul_of_nonneg_left hprod' (abs_nonneg _)
    _ ≤ 1 := by simpa [B] using hscalar
theorem aux_leftBumpOneLong_R_ge_two (k : ℤ) (hk : k ≤ -1) :
    (2 : ℝ) ≤ (2 : ℝ) ^ (-k) := by
  calc
    (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
    _ ≤ (2 : ℝ) ^ (-k) :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
theorem aux_leftBumpOneLong_zpow_twice_rpow (k : ℤ) :
    (2 : ℝ) ^ (2 * k) = Real.rpow ((2 : ℝ) ^ (-k)) (-2 : ℝ) := by
  let R : ℝ := (2 : ℝ) ^ (-k)
  have hR : (2 : ℝ) ^ k = R⁻¹ := by
    simp [R, zpow_neg]
  calc
    (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
      rw [show 2 * k = k * 2 by ring, zpow_mul]
      rfl
    _ = (R⁻¹) ^ 2 := by rw [hR]
    _ = R ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
      norm_num
    _ = Real.rpow R (-2 : ℝ) := by
      simp
theorem aux_leftBumpOneLong_c_scale_physical (k : ℤ) :
    let R : ℝ := (2 : ℝ) ^ (-k)
    let C : ℝ := C_thetaPrimitive 2
    let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
    c * (((2 : ℝ) ^ k * C) * ((2 : ℝ) ^ k * C)) =
      (16 : ℝ)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) := by
  dsimp
  let R : ℝ := (2 : ℝ) ^ (-k)
  let C : ℝ := C_thetaPrimitive 2
  change (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ) *
      (((2 : ℝ) ^ k * C) * ((2 : ℝ) ^ k * C)) =
        (16 : ℝ)⁻¹ * Real.rpow R (-(3 / 2 : ℝ))
  have hR : (2 : ℝ) ^ k = R⁻¹ := by
    simp [R, zpow_neg]
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hCpos : 0 < C := by
    dsimp [C]
    norm_num [C_thetaPrimitive, C_uniPair]
  rw [hR]
  calc
    (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ) *
        (R⁻¹ * C * (R⁻¹ * C)) =
      (16 : ℝ)⁻¹ * (R⁻¹ * R⁻¹) * Real.rpow R (1 / 2 : ℝ) := by
        field_simp [hCpos.ne']
    _ = (16 : ℝ)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) := by
      have hpow : R⁻¹ * R⁻¹ = Real.rpow R (-2 : ℝ) := by
        calc
          R⁻¹ * R⁻¹ = R ^ (-2 : ℤ) := by
            rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
            field_simp [hRpos.ne']
          _ = Real.rpow R (-2 : ℝ) := by
            simp
      calc
        (16 : ℝ)⁻¹ * (R⁻¹ * R⁻¹) * Real.rpow R (1 / 2 : ℝ) =
            (16 : ℝ)⁻¹ * (Real.rpow R (-2 : ℝ) *
              Real.rpow R (1 / 2 : ℝ)) := by rw [hpow]; ring
        _ = (16 : ℝ)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) := by
            have hsum : Real.rpow R (-2 : ℝ) * Real.rpow R (1 / 2 : ℝ) =
                Real.rpow R (-(3 / 2 : ℝ)) := by
              calc
                Real.rpow R (-2 : ℝ) * Real.rpow R (1 / 2 : ℝ) =
                    Real.rpow R ((-2 : ℝ) + (1 / 2 : ℝ)) :=
                  (Real.rpow_add hRpos (-2 : ℝ) (1 / 2 : ℝ)).symm
                _ = Real.rpow R (-(3 / 2 : ℝ)) := by
                  congr 1
                  ring
            rw [hsum]
theorem aux_leftBumpOneLong_phiFour_decay (b : windowBasedBumpFunctions)
    (k : ℤ) (x : ℝ) :
    |phiFourSchwartz b k x| ≤
      (2 : ℝ) ^ k * C_thetaPrimitive 2 *
        bracketBump (x - (2 : ℝ) ^ (-k)) ^ 2 := by
  rw [phiFourSchwartz_apply, windowBasedBumpFunctions.phiFour, abs_mul,
    abs_of_pos (zpow_pos (by norm_num) _)]
  simpa [mul_assoc] using
    (mul_le_mul_of_nonneg_left
      ((thetaPrimitive b 2 (by norm_num) (by norm_num [N_uniPair])).2.2.1
        (x - (2 : ℝ) ^ (-k)))
      (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le)
theorem aux_leftBumpOneLong_W_decay_dominates (v : RealPlane) :
    Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
          Real.rpow (bracketBump v.2) (3 / 2 : ℝ) +
        Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ) ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  rw [Fin.sum_univ_two]
  have hfirst : Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
      Real.rpow (bracketBump v.2) (3 / 2 : ℝ) =
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (0 : Fin 2) v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (0 : Fin 2) v).2) := by
    rw [W, if_pos rfl, aux_leftBumpOneShort_scaledBracket_one_eq_rpow,
      aux_leftBumpOneShort_scaledBracket_one_eq_rpow]
  rw [← hfirst]
  simpa [add_comm] using
    (add_le_add_left (aux_leftBumpOneShort_offcenter_second_term_le_whitney v)
      (Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
        Real.rpow (bracketBump v.2) (3 / 2 : ℝ)))
theorem aux_leftBumpOneLong_data_decay (b : windowBasedBumpFunctions) (k : ℤ)
    (hk : k ≤ -1) :
    let R : ℝ := (2 : ℝ) ^ (-k)
    let C : ℝ := C_thetaPrimitive 2
    let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
    ∀ v : RealPlane,
      |c * tensorSquare (phiFourSchwartz b k) v| ≤
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  dsimp
  let R : ℝ := (2 : ℝ) ^ (-k)
  let C : ℝ := C_thetaPrimitive 2
  let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
  change ∀ v : RealPlane,
    |c * tensorSquare (phiFourSchwartz b k) v| ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)
  have hRtwo : 2 ≤ R := by
    dsimp [R]
    exact aux_leftBumpOneLong_R_ge_two k hk
  have hc : 0 ≤ c := by
    have hC : 0 < C := by
      dsimp [C]
      norm_num [C_thetaPrimitive, C_uniPair]
    dsimp [c]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Real.rpow_nonneg (by positivity) _)
  intro v
  rw [tensorSquare, abs_mul, abs_of_nonneg hc, abs_mul]
  have h0 := aux_leftBumpOneLong_phiFour_decay b k v.1
  have h1 := aux_leftBumpOneLong_phiFour_decay b k v.2
  have hprod :
      |phiFourSchwartz b k v.1| * |phiFourSchwartz b k v.2| ≤
        ((2 : ℝ) ^ k * C) * ((2 : ℝ) ^ k * C) *
          (bracketBump (v.1 - R) ^ 2 * bracketBump (v.2 - R) ^ 2) := by
    have h0' : |phiFourSchwartz b k v.1| ≤
        (2 : ℝ) ^ k * C * bracketBump (v.1 - R) ^ 2 := by
      simpa [R, C, mul_assoc] using h0
    have h1' : |phiFourSchwartz b k v.2| ≤
        (2 : ℝ) ^ k * C * bracketBump (v.2 - R) ^ 2 := by
      simpa [R, C, mul_assoc] using h1
    have hCpos : 0 < C := by
      dsimp [C]
      norm_num [C_thetaPrimitive, C_uniPair]
    have hrightnonneg : 0 ≤
        (2 : ℝ) ^ k * C * bracketBump (v.2 - R) ^ 2 := by
      exact mul_nonneg
        (mul_nonneg (zpow_pos (by norm_num) _).le hCpos.le)
        (sq_nonneg _)
    have hleftnonneg : 0 ≤
        (2 : ℝ) ^ k * C * bracketBump (v.1 - R) ^ 2 := by
      exact mul_nonneg
        (mul_nonneg (zpow_pos (by norm_num) _).le hCpos.le)
        (sq_nonneg _)
    calc
      |phiFourSchwartz b k v.1| * |phiFourSchwartz b k v.2| ≤
          ((2 : ℝ) ^ k * C * bracketBump (v.1 - R) ^ 2) *
            ((2 : ℝ) ^ k * C * bracketBump (v.2 - R) ^ 2) :=
        mul_le_mul h0' h1' (abs_nonneg _) hleftnonneg
      _ = ((2 : ℝ) ^ k * C) * ((2 : ℝ) ^ k * C) *
          (bracketBump (v.1 - R) ^ 2 * bracketBump (v.2 - R) ^ 2) := by ring
  have hcoef := aux_leftBumpOneLong_c_scale_physical k
  change c * (|phiFourSchwartz b k v.1| * |phiFourSchwartz b k v.2|) ≤ _
  calc
    c * (|phiFourSchwartz b k v.1| * |phiFourSchwartz b k v.2|) ≤
        c * (((2 : ℝ) ^ k * C) * ((2 : ℝ) ^ k * C) *
          (bracketBump (v.1 - R) ^ 2 * bracketBump (v.2 - R) ^ 2)) := by
      gcongr
    _ = (16 : ℝ)⁻¹ *
        (Real.rpow R (-(3 / 2 : ℝ)) *
          (bracketBump (v.1 - R) ^ 2 * bracketBump (v.2 - R) ^ 2)) := by
      rw [← mul_assoc, hcoef]
      ring
    _ ≤ Real.rpow (bracketBump v.1) (3 / 2 : ℝ) *
          Real.rpow (bracketBump v.2) (3 / 2 : ℝ) +
        Real.rpow (bracketBump (v.1 + v.2)) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (v.1 - v.2)) (3 / 2 : ℝ) := by
      have hsharp := aux_leftBumpOneLong_shifted_bracket_decay R v.1 v.2 hRtwo
      nlinarith
    _ ≤ ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) :=
      aux_leftBumpOneLong_W_decay_dominates v
theorem aux_leftBumpOneLong_c_diagonal_scalar (k : ℤ) (hk : k ≤ -1) :
    let R : ℝ := (2 : ℝ) ^ (-k)
    let C : ℝ := C_thetaPrimitive 2
    let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
    |c * (2 : ℝ) ^ (2 * k)| *
      (4 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2) ≤ 1 := by
  dsimp
  let R : ℝ := (2 : ℝ) ^ (-k)
  let C : ℝ := C_thetaPrimitive 2
  let B : ℝ := (2 : ℝ) ^ 14 * C_uniPair
  change |(16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ) *
      (2 : ℝ) ^ (2 * k)| * (4 * B ^ 2) ≤ 1
  have hRtwo : 2 ≤ R := by
    dsimp [R]
    exact aux_leftBumpOneLong_R_ge_two k hk
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hRtwo
  have hC : C = 4 * B := by
    dsimp [C, B]
    norm_num [C_thetaPrimitive]
    ring
  have hCpos : 0 < C := by
    rw [hC]
    have : 0 < B := by dsimp [B]; norm_num [C_uniPair]
    positivity
  have hneg : Real.rpow R (-(3 / 2 : ℝ)) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hRtwo]) (by norm_num)
  rw [aux_leftBumpOneLong_zpow_twice_rpow]
  have hscale :
      (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ) *
          Real.rpow R (-2 : ℝ) =
        (16 * C ^ 2)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) := by
    calc
      (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ) *
          Real.rpow R (-2 : ℝ) =
        (16 * C ^ 2)⁻¹ *
          (Real.rpow R (1 / 2 : ℝ) * Real.rpow R (-2 : ℝ)) := by ring
      _ = (16 * C ^ 2)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) := by
        have hsum : Real.rpow R (1 / 2 : ℝ) * Real.rpow R (-2 : ℝ) =
            Real.rpow R (-(3 / 2 : ℝ)) := by
          calc
            Real.rpow R (1 / 2 : ℝ) * Real.rpow R (-2 : ℝ) =
                Real.rpow R ((1 / 2 : ℝ) + (-2 : ℝ)) :=
              (Real.rpow_add hRpos (1 / 2 : ℝ) (-2 : ℝ)).symm
            _ = Real.rpow R (-(3 / 2 : ℝ)) := by
              congr 1
              ring
        rw [hsum]
  have hnonneg : 0 ≤
      (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ) *
        Real.rpow R (-2 : ℝ) := by
    have hden : 0 < 16 * C ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos hCpos)
    exact mul_nonneg
      (mul_nonneg (inv_pos.mpr hden).le (Real.rpow_pos_of_pos hRpos _).le)
      (Real.rpow_pos_of_pos hRpos _).le
  rw [abs_of_nonneg hnonneg, hscale, hC]
  have hBpos : 0 < B := by dsimp [B]; norm_num [C_uniPair]
  calc
    (16 * (4 * B) ^ 2)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) *
        (4 * B ^ 2) =
      (64 : ℝ)⁻¹ * Real.rpow R (-(3 / 2 : ℝ)) := by
        field_simp [hBpos.ne']
        ring
    _ ≤ 1 := by nlinarith
noncomputable def aux_leftBumpOneLong_data (b : windowBasedBumpFunctions)
    (k : ℤ) (hk : k ≤ -1) (hpsi : phiFourSchwartz b k ≠ 0) :
    WhitneyKernelData :=
  let R : ℝ := (2 : ℝ) ^ (-k)
  let C : ℝ := C_thetaPrimitive 2
  let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
  aux_tensorWhitneyData (phiFourSchwartz b k)
    (aux_leftBumpOneLong_phiFour_support b k)
    c (by
      dsimp [c, C]
      have hC : 0 < C_thetaPrimitive 2 := by
        norm_num [C_thetaPrimitive, C_uniPair]
      apply mul_pos
      · exact inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hC))
      · exact Real.rpow_pos_of_pos (by positivity) _)
    hpsi
    (fun m hm xi =>
      aux_leftBumpOneLong_diagonal_bound b k c
        (aux_leftBumpOneLong_c_diagonal_scalar k hk) m hm xi)
    (aux_leftBumpOneLong_data_decay b k hk)
noncomputable def C_leftBumpOne (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 7 * Real.sqrt (C_leftBumpOneShortOne n) *
      Real.sqrt (C_leftBumpOneShortTwo n) + 2 * C_leftBumpOneLong n
noncomputable def aux_leftBumpOne_scaleKernel
    (phi : SchwartzMap ℝ ℝ) (t : ℝ) : ℝ → ℝ :=
  fun s ↦ t⁻¹ * phi (t⁻¹ * s)
theorem aux_leftBumpOne_scaleKernel_memLp (phi : SchwartzMap ℝ ℝ) (t : ℝ) :
    MemLp (aux_leftBumpOne_scaleKernel phi t) 2 volume := by
  by_cases ht : t = 0
  · subst t
    have : aux_leftBumpOne_scaleKernel phi 0 = 0 := by
      funext s
      simp [aux_leftBumpOne_scaleKernel]
    rw [this]
    exact MemLp.zero
  · have hmeas : AEStronglyMeasurable (aux_leftBumpOne_scaleKernel phi t) volume := by
      change AEStronglyMeasurable (fun s : ℝ ↦ t⁻¹ * phi (t⁻¹ * s)) (volume : Measure ℝ)
      exact (continuous_const.mul
        (phi.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hmeas).mpr
    have hsq : Integrable (fun s : ℝ ↦ phi s ^ 2) (volume : Measure ℝ) :=
      (phi.memLp 2).integrable_sq
    have hrescale : Integrable (fun s : ℝ ↦
        t⁻¹ ^ 2 * phi (t⁻¹ * s) ^ 2) (volume : Measure ℝ) :=
      (hsq.comp_mul_left' (inv_ne_zero ht)).const_mul (t⁻¹ ^ 2)
    have heq : (fun s : ℝ ↦ aux_leftBumpOne_scaleKernel phi t s ^ 2) =
        fun s ↦ t⁻¹ ^ 2 * phi (t⁻¹ * s) ^ 2 := by
      funext s
      dsimp [aux_leftBumpOne_scaleKernel]
      ring
    rw [heq]
    exact hrescale
noncomputable def aux_leftBumpOne_averageLp {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (aux_twistedAverage_memLp hn f.1 (aux_leftBumpOne_scaleKernel phi t)
    (aux_leftBumpOne_scaleKernel_memLp phi t)).toLp _
noncomputable def aux_leftBumpOne_intEnergy (d : ℤ → ℤ → ℝ≥0∞) {J : ℕ}
    (t : Fin (J + 1) → ℤ) : ℝ≥0∞ :=
  ∑ j : Fin J, d (t j.succ) (t j.castSucc)
def aux_leftBumpOne_scaleMul (lambda : ℝ) (hlambda : 0 < lambda)
    {J : ℕ} (t : aux_scaleChain J) : aux_scaleChain J :=
  ⟨fun j ↦ lambda * t.1 j,
    ⟨by
      intro i j hij
      exact mul_lt_mul_of_pos_left (t.2.1 hij) hlambda,
    by
      intro j
      exact mul_pos hlambda (t.2.2 j)⟩⟩
noncomputable def C_mainTwistedTheorem (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 2 *
    (C_mainBumpOne n + (2 : ℝ) ^ 6 * C_mainBumpTwo n + C_leftBump n +
      (2 : ℝ) ^ 6 * C_leftBumpOne n)
open Filter Finset Topology
noncomputable def aux_mainTwisted_delta
    (b : windowBasedBumpFunctions) (N : ℕ) : ℝ → ℝ :=
  fun x => b.smoothingPartialSum (N + 1) x - b.smoothingPartialSum N x
noncomputable def aux_mainTwisted_jumpNorm {n J : ℕ}
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (j : Fin J) (chi : ℝ → ℝ) : ℝ≥0∞ :=
  eLpNorm
    (fun x ↦ twistedAverageAtScale (t.1 j.succ) chi (fun i y ↦ f i y) x -
      twistedAverageAtScale (t.1 j.castSucc) chi (fun i y ↦ f i y) x)
    2 volume
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
noncomputable def aux_mainTwisted_low_jumpNorm {n J : ℕ}
    (t : aux_scaleChain J)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (chi : ℝ → ℝ) (j : Fin J) : ℝ≥0∞ :=
  eLpNorm
    (fun x ↦ twistedAverageAtScale (t.1 j.succ) chi (fun i y ↦ f i y) x -
      twistedAverageAtScale (t.1 j.castSucc) chi (fun i y ↦ f i y) x)
    2 volume
end
end Auto


