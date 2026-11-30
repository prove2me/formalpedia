-- Prove2me | Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
-- name    : LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:22:11.04242+00:00
-- url     : https://prove2.me/theorems/3ee14b5c-303f-58c6-b57e-b2d2b05b9321
-- title:
--   On Diagonal Off Diagonal
-- statement:
--   Definitions and structural lemmas for On Diagonal Off Diagonal, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_ef.hex_51.Thm_Auto_SchwartzMap_memW0
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_9d.hex_01.Thm_Auto_aux_fourScaleGaussian_rescaledSmoothDecay2
public import Theorems.hex_29.hex_b1.Thm_Auto_aux_fourier_tensor_two_eq
public import Theorems.hex_02.hex_59.Thm_Auto_aux_inv_two_pi_lt_sixth
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_17.hex_d7.Thm_Auto_aux_scaledBracketBump_scale_le
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A
public import Theorems.hex_8b.hex_5b.Thm_Auto_smoothDecay2
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
noncomputable def aux_liftPlaneKernel (M : RealPlane → ℝ) : MKernel 1 :=
  fun y => M (y.1 0, y.2 0)
noncomputable def aux_diagonalConvolution (M : RealPlane → ℝ) (phi : ℝ → ℝ) :
    RealPlane → ℝ :=
  fun v => ∫ q : ℝ, M (v.1 - q, v.2 - q) * phi q
noncomputable def aux_diagonalBandKernel (M : ℤ → RealPlane → ℝ) (a : ℤ → ℝ)
    (h : ℕ) (j : ℤ) : RealPlane → ℝ :=
  aux_diagonalConvolution (M j)
      (fun q => standardBumpRescale (rhoLowerScale a h j) q -
        standardBumpRescale (rhoUpperScale a h j) q)
noncomputable def aux_diagonalBandSequence (D : ReductionData) (h : ℕ) :
    KernelSequence 1 :=
  fun j => aux_liftPlaneKernel (aux_diagonalBandKernel D.kernel D.a h j)
noncomputable def C_diagonalBandReduction : ℝ :=
  (2 : ℝ) ^ 4 * Real.sqrt (C_nReduction * C_increaseDataReduction) +
    (2 : ℝ) ^ 3 * C_increaseDataReduction
noncomputable def liftPlaneEquiv :
    (RealVector 1 × RealVector 1) ≃L[ℝ] RealPlane :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).prodCongr
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))
noncomputable def aux_largeScaleSmoothing (M : RealPlane → ℝ) (t : ℝ) : RealPlane → ℝ :=
  aux_diagonalConvolution M (standardBumpRescale t)
noncomputable def aux_planeFourier (M : RealPlane → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  FourierTransform.fourier
    (fun v : EuclideanSpace ℝ (Fin 2) => (M (v 0, v 1) : ℂ))
def aux_frequencyDiagonalBound (D : ReductionData) : Prop :=
  ∀ j : ℤ,
    Function.support
      (aux_planeFourier (D.kernel j)) ⊆
        {z : EuclideanSpace ℝ (Fin 2) |
          |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * (D.a (j - 1))⁻¹}
noncomputable def aux_vanishingDiagonalDirection :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]
theorem aux_memW0_complex_ofReal_vanishing {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : MemW0 f) : MemW0 (fun x => (f x : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp hf.1, ?_⟩
  have henv : wienerEnvelope (fun x => (f x : ℂ)) 1 = wienerEnvelope f 1 := by
    funext x
    simp [wienerEnvelope, Complex.norm_real, Real.norm_eq_abs]
  rw [henv]
  exact hf.2
noncomputable def aux_windowRescale (phi : SchwartzMap ℝ ℝ) (t : ℝ) : ℝ → ℝ :=
  fun x => t⁻¹ * phi (t⁻¹ * x)
noncomputable def aux_oneScaleWindowKernel (phi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ)
    (j : ℤ) : RealPlane → ℝ :=
  fun v => tensorSquare (aux_windowRescale phi (a (j - 1))) v -
    tensorSquare (aux_windowRescale phi (a j)) v
noncomputable def aux_oneScaleWindowSequence (phi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    KernelSequence 1 :=
  fun j => aux_liftPlaneKernel (aux_oneScaleWindowKernel phi a j)
noncomputable def C_oneScaleEstimateWindow : ℝ :=
  (2 : ℝ) ^ 9 * C_uniPair ^ 2
theorem aux_schwartzMap_memW0_real (phi : SchwartzMap ℝ ℝ) : MemW0 phi := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let Phi : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e phi
  have hPhi : MemW0 Phi := SchwartzMap.memW0 Phi
  have hraw := aux_memW0_comp_continuousLinearEquiv hPhi e.symm
  convert hraw using 1
  funext x
  change phi x = phi (e (e.symm x))
  rw [e.apply_symm_apply]
theorem aux_windowRescale_memW0 (phi : SchwartzMap ℝ ℝ) {t : ℝ} (ht : 0 < t) :
    MemW0 (aux_windowRescale phi t) := by
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht.ne'))
  let Phi : SchwartzMap ℝ ℝ :=
    t⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e phi
  have hPhi : MemW0 Phi := aux_schwartzMap_memW0_real Phi
  convert hPhi using 1
  funext x
  simp [Phi, e, aux_windowRescale, ContinuousLinearEquiv.smulLeft_apply_apply]
theorem aux_window_decay (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) (x : ℝ) :
    |phi x| ≤ 8 * C_uniPair * bracketBump x ^ 2 := by
  let q : ℝ → ℂ := FourierTransform.fourier (fun y : ℝ => (phi y : ℂ))
  have hqCont : ContDiff ℝ 2 q := by
    let phiC : SchwartzMap ℝ ℂ :=
      phi.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    have hs : ContDiff ℝ 2 (FourierTransform.fourier phiC : ℝ → ℂ) :=
      (FourierTransform.fourier phiC).smooth 2
    have hphiC : (phiC : ℝ → ℂ) = fun y : ℝ => (phi y : ℂ) := by
      funext y
      simp [phiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hphiC] at hs
    exact hs
  have hqSupp : tsupport q ⊆ Set.Icc (-1 : ℝ) 1 := by
    dsimp [q]
    exact closure_minimal hwin.2.2.1 isClosed_Icc
  have hqzero : ∀ xi : ℝ, ‖q xi‖ ≤ C_uniPair := by
    intro xi
    by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
    · exact hwin.2.2.2.2 xi hxi 0 (by omega)
    · have hqSupp' : Function.support q ⊆ Set.Icc (-1 : ℝ) 1 :=
        (subset_tsupport _).trans hqSupp
      have hzero : q xi = 0 := by
        apply Function.notMem_support.mp
        intro hqxi
        exact hxi (hqSupp' hqxi)
      rw [hzero, norm_zero]
      norm_num [C_uniPair]
  have hfac : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 ≤ 1 := by
    have hbase : (2 * Real.pi)⁻¹ ≤ 1 := by
      exact (le_of_lt aux_inv_two_pi_lt_sixth).trans (by norm_num)
    exact pow_le_one₀ (by positivity) hbase
  have hqNth : ∀ xi : ℝ,
      ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * ‖iteratedDeriv 2 q xi‖ ≤ C_uniPair := by
    intro xi
    have hderiv : ‖iteratedDeriv 2 q xi‖ ≤ C_uniPair := by
      by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
      · exact hwin.2.2.2.2 xi hxi 2 (by norm_num [N_uniPair])
      · have hderivSupp : Function.support (iteratedDeriv 2 q) ⊆ Set.Icc (-1 : ℝ) 1 :=
          (subset_tsupport _).trans
            ((aux_tsupport_iteratedDeriv_subset q 2).trans hqSupp)
        have hzero : iteratedDeriv 2 q xi = 0 := by
          apply Function.notMem_support.mp
          intro hqxi
          exact hxi (hderivSupp hqxi)
        rw [hzero, norm_zero]
        norm_num [C_uniPair]
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * ‖iteratedDeriv 2 q xi‖ ≤
          1 * ‖iteratedDeriv 2 q xi‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      _ = ‖iteratedDeriv 2 q xi‖ := one_mul _
      _ ≤ C_uniPair := hderiv
  have hphiCont : Continuous (fun y : ℝ => (phi y : ℂ)) :=
    Complex.ofRealCLM.continuous.comp phi.continuous
  have hphiInt : Integrable (fun y : ℝ => (phi y : ℂ)) := phi.integrable.ofReal
  have hqCompact : HasCompactSupport q :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hqSupp
  have hqInt : Integrable q := hqCont.continuous.integrable_of_hasCompactSupport hqCompact
  have hinv : FourierTransformInv.fourierInv q = fun y : ℝ => (phi y : ℂ) := by
    dsimp [q]
    exact hphiCont.fourierInv_fourier_eq hphiInt hqInt
  have hdecay := aux_fourScaleGaussian_rescaledSmoothDecay2 2 (by norm_num)
    q hqCont hqSupp C_uniPair C_uniPair (1 : ℝ)
    (by norm_num [C_uniPair]) (by norm_num [C_uniPair]) hqzero hqNth (by norm_num)
  have hqone : (fun xi : ℝ => q ((1 : ℝ) * xi)) = q := by
    funext xi
    simp
  rw [hqone, hinv] at hdecay
  have hpoint := hdecay.2 x
  change ‖(phi x : ℂ)‖ ≤ _ at hpoint
  rw [Complex.norm_real] at hpoint
  norm_num [C_smoothDecay2, scaledBracketBump, bracketBump, inv_pow] at hpoint ⊢
  exact hpoint
theorem scaleEstimate (x lambda s : ℝ) (hlambda : 0 < lambda) (hs : 0 < s) :
    scaledBracketBump 2 (lambda * s) x ≤
      max lambda lambda⁻¹ * scaledBracketBump 2 s x := by
  have hformula (t : ℝ) (ht : 0 < t) :
      scaledBracketBump 2 t x = t / (t + |x|) ^ 2 := by
    unfold scaledBracketBump
    have htne : t ≠ 0 := ne_of_gt ht
    have hsumne : t + |x| ≠ 0 := ne_of_gt
      (add_pos_of_pos_of_nonneg ht (abs_nonneg x))
    have hinnerne : 1 + t⁻¹ * |x| ≠ 0 := ne_of_gt (by positivity)
    rw [abs_mul, abs_inv, abs_of_pos ht]
    field_simp [htne, hsumne, hinnerne]
  by_cases hlambda_one : 1 ≤ lambda
  · have hscale : s ≤ lambda * s := by nlinarith
    have hsum : s + |x| ≤ lambda * s + |x| := by linarith
    have hsum_pos : 0 < s + |x| := by positivity
    have hden : (s + |x|) ^ 2 ≤ (lambda * s + |x|) ^ 2 :=
      pow_le_pow_left₀ hsum_pos.le hsum 2
    rw [hformula (lambda * s) (mul_pos hlambda hs), hformula s hs]
    calc
      lambda * s / (lambda * s + |x|) ^ 2 ≤
          lambda * s / (s + |x|) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hlambda.le hs.le) (pow_pos hsum_pos _) hden
      _ = lambda * (s / (s + |x|) ^ 2) := by ring
      _ ≤ max lambda lambda⁻¹ * (s / (s + |x|) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlambda_le : lambda ≤ 1 := le_of_not_ge hlambda_one
    have hscale : lambda * s ≤ s := by nlinarith
    have hAeq : lambda⁻¹ * (lambda * s) = s := by
      field_simp [ne_of_gt hlambda]
    have hcomp := aux_scaledBracketBump_scale_le 2
      (s := lambda * s) (t := s) (A := lambda⁻¹) (x := x)
      (mul_pos hlambda hs) hs hscale (inv_nonneg.mpr hlambda.le) (by rw [hAeq])
    calc
      scaledBracketBump 2 (lambda * s) x ≤ lambda⁻¹ * scaledBracketBump 2 s x := hcomp
      _ ≤ max lambda lambda⁻¹ * scaledBracketBump 2 s x :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (aux_scaledBracketBump_nonneg 2 hs x)
noncomputable def aux_nonWhitneyKernel (phi0 phi1 : SchwartzMap ℝ ℝ) (a : ℤ → ℝ)
    (j : ℤ) : RealPlane → ℝ :=
  tensorSquare (fun x => aux_windowRescale phi0 (a (j - 1)) x -
    aux_windowRescale phi1 (a j) x)
noncomputable def aux_nonWhitneySequence (phi0 phi1 : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    KernelSequence 1 :=
  fun j => aux_liftPlaneKernel (aux_nonWhitneyKernel phi0 phi1 a j)
noncomputable def C_inductPositiveTermsReductionNonWhitney : ℝ :=
  C_oneScaleEstimateWindow +
    128 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) * C_smoothDecay2 2 ^ 2 *
      C_diagonalBandReduction
noncomputable def aux_nonWhitneyCorrection (phi0 phi1 : SchwartzMap ℝ ℝ)
    (a : ℤ → ℝ) (j : ℤ) : RealPlane → ℝ :=
  aux_nonWhitneyKernel phi0 phi1 a j - aux_oneScaleWindowKernel phi0 a j
theorem aux_nonWhitneyCorrection_memW0 (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (j : ℤ) :
    MemW0 (aux_nonWhitneyCorrection phi0 phi1 a j) := by
  apply aux_memW0_sub
  · apply aux_memW0_tensorSquare
    apply aux_memW0_sub
    · exact aux_windowRescale_memW0 phi0 (ha _).1
    · exact aux_windowRescale_memW0 phi1 (ha _).1
  · apply aux_memW0_sub
    · apply aux_memW0_tensorSquare
      exact aux_windowRescale_memW0 phi0 (ha _).1
    · apply aux_memW0_tensorSquare
      exact aux_windowRescale_memW0 phi0 (ha _).1
noncomputable def aux_nonWhitneyBase (a : ℤ → ℝ) : ℤ → ℝ :=
  fun j => (4 : ℝ)⁻¹ * a j
noncomputable def aux_nonWhitneyPrev (a : ℤ → ℝ) : ℤ → ℝ :=
  fun j => aux_nonWhitneyBase a (j - 1)
theorem aux_nonWhitneyBase_spaced (a : ℤ → ℝ) (ha : SpacedSequence a) :
    SpacedSequence (aux_nonWhitneyBase a) := by
  change SpacedSequence (fun j => (4 : ℝ)⁻¹ * a j)
  exact smul_mem_A ha (by norm_num)
theorem aux_nonWhitneyPrev_spaced (a : ℤ → ℝ) (ha : SpacedSequence a) :
    SpacedSequence (aux_nonWhitneyPrev a) := by
  have h := shift_mem_A (aux_nonWhitneyBase_spaced a ha) (-1)
  convert h using 1
  funext j
  simp only [aux_nonWhitneyPrev]
  congr 1
theorem aux_nonWhitneyPrev_distance (a : ℤ → ℝ) (ha : SpacedSequence a) :
    SequenceDistance (aux_nonWhitneyBase a) (aux_nonWhitneyPrev a) ≤
      (1 : WithTop ℕ) := by
  apply aux_sequenceDistance_le_of_within
  intro j
  constructor
  · change aux_nonWhitneyBase a (j - (1 : ℕ)) ≤ aux_nonWhitneyBase a (j - 1)
    rfl
  · change aux_nonWhitneyBase a (j - 1) ≤ aux_nonWhitneyBase a (j + (1 : ℕ))
    apply aux_spacedSequence_monotone (aux_nonWhitneyBase_spaced a ha)
    omega
theorem aux_nonWhitneyBase_distance (a : ℤ → ℝ) (ha : SpacedSequence a) :
    SequenceDistance (aux_nonWhitneyBase a) (aux_nonWhitneyBase a) ≤
      (1 : WithTop ℕ) := by
  apply aux_sequenceDistance_le_of_within
  intro j
  constructor
  · apply aux_spacedSequence_monotone (aux_nonWhitneyBase_spaced a ha)
    omega
  · apply aux_spacedSequence_monotone (aux_nonWhitneyBase_spaced a ha)
    omega
noncomputable def aux_nonWhitneyTriple (a : ℤ → ℝ) (ha : SpacedSequence a)
    (u : Fin 2 × Fin 2) : ReductionScaleTriple (aux_nonWhitneyBase a) where
  left := if u.1 = 0 then aux_nonWhitneyPrev a else aux_nonWhitneyBase a
  right := if u.2 = 0 then aux_nonWhitneyPrev a else aux_nonWhitneyBase a
  orientation := 0
  left_spaced := by
    split
    · exact aux_nonWhitneyPrev_spaced a ha
    · exact aux_nonWhitneyBase_spaced a ha
  right_spaced := by
    split
    · exact aux_nonWhitneyPrev_spaced a ha
    · exact aux_nonWhitneyBase_spaced a ha
  left_distance := by
    split
    · exact aux_nonWhitneyPrev_distance a ha
    · exact aux_nonWhitneyBase_distance a ha
  right_distance := by
    split
    · exact aux_nonWhitneyPrev_distance a ha
    · exact aux_nonWhitneyBase_distance a ha
  left_le_base := by
    intro j
    split
    · change aux_nonWhitneyBase a (j - 1) ≤ aux_nonWhitneyBase a j
      apply aux_spacedSequence_monotone (aux_nonWhitneyBase_spaced a ha)
      omega
    · rfl
  right_le_base := by
    intro j
    split
    · change aux_nonWhitneyBase a (j - 1) ≤ aux_nonWhitneyBase a j
      apply aux_spacedSequence_monotone (aux_nonWhitneyBase_spaced a ha)
      omega
    · rfl
noncomputable def aux_nonWhitneyTriples (a : ℤ → ℝ) (ha : SpacedSequence a) :
    Finset (ReductionScaleTriple (aux_nonWhitneyBase a)) := by
  classical
  exact Finset.univ.image (aux_nonWhitneyTriple a ha)
theorem aux_nonWhitneyBase_prev_ne (a : ℤ → ℝ) (ha : SpacedSequence a) :
    aux_nonWhitneyPrev a ≠ aux_nonWhitneyBase a := by
  intro h
  have hzero := congrFun h (0 : ℤ)
  have hstep := (aux_nonWhitneyBase_spaced a ha (-1)).2
  have hpos := (aux_nonWhitneyBase_spaced a ha (-1)).1
  change aux_nonWhitneyBase a (-1) = aux_nonWhitneyBase a 0 at hzero
  have hstep' : 2 * aux_nonWhitneyBase a (-1) ≤ aux_nonWhitneyBase a 0 := by
    convert hstep using 1; ring_nf
  nlinarith
theorem aux_nonWhitneyTriple_injective (a : ℤ → ℝ) (ha : SpacedSequence a) :
    Function.Injective (aux_nonWhitneyTriple a ha) := by
  intro u w huw
  rcases u with ⟨u0, u1⟩
  rcases w with ⟨w0, w1⟩
  have hleft := congrArg ReductionScaleTriple.left huw
  have hright := congrArg ReductionScaleTriple.right huw
  have hu0 : u0 = w0 := by
    fin_cases u0 <;> fin_cases w0 <;> try rfl
    all_goals exfalso
    · apply aux_nonWhitneyBase_prev_ne a ha
      simpa [aux_nonWhitneyTriple] using hleft
    · apply aux_nonWhitneyBase_prev_ne a ha
      simpa [aux_nonWhitneyTriple] using hleft.symm
  have hu1 : u1 = w1 := by
    fin_cases u1 <;> fin_cases w1 <;> try rfl
    all_goals exfalso
    · apply aux_nonWhitneyBase_prev_ne a ha
      simpa [aux_nonWhitneyTriple] using hright
    · apply aux_nonWhitneyBase_prev_ne a ha
      simpa [aux_nonWhitneyTriple] using hright.symm
  exact Prod.ext hu0 hu1
theorem aux_nonWhitneyTriples_card (a : ℤ → ℝ) (ha : SpacedSequence a) :
    (aux_nonWhitneyTriples a ha).card ≤ 5 := by
  classical
  unfold aux_nonWhitneyTriples
  calc
    (aux_nonWhitneyTriples a ha).card ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card :=
      Finset.card_image_le
    _ = 4 := by simp
    _ ≤ 5 := by norm_num
theorem aux_nonWhitney_windowRescale_decay (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |aux_windowRescale phi t x| ≤
      8 * C_uniPair * scaledBracketBump 2 t x := by
  have h := aux_window_decay phi hwin (t⁻¹ * x)
  unfold aux_windowRescale
  rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
  calc
    t⁻¹ * |phi (t⁻¹ * x)| ≤
        t⁻¹ * (8 * C_uniPair * bracketBump (t⁻¹ * x) ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
    _ = 8 * C_uniPair * scaledBracketBump 2 t x := by
      unfold scaledBracketBump bracketBump
      ring
theorem aux_nonWhitney_window_constant_bound :
    8 * C_uniPair ≤
      2 * C_smoothDecay2 2 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 2) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hp_le : 2 * Real.pi ≤ 8 := by
    nlinarith [Real.pi_lt_four]
  have hratio : (4096 : ℝ) ≤ C_uniPair / (2 * Real.pi) := by
    apply (le_div_iff₀ hp).2
    norm_num [C_uniPair]
    nlinarith
  have hsq : C_uniPair ≤ (C_uniPair / (2 * Real.pi)) ^ 2 := by
    have hmul := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 4096) hratio
    norm_num [C_uniPair, pow_two] at hmul ⊢
    nlinarith
  calc
    8 * C_uniPair ≤ 8 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hsq.trans (le_max_right _ _)) (by norm_num)
    _ = 2 * C_smoothDecay2 2 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 2) := by
      norm_num [C_smoothDecay2]
theorem aux_nonWhitney_windowRescale_decay' (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |aux_windowRescale phi t x| ≤
      (2 * C_smoothDecay2 2 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 2)) *
        scaledBracketBump 2 t x := by
  exact (aux_nonWhitney_windowRescale_decay phi hwin ht x).trans
    (mul_le_mul_of_nonneg_right aux_nonWhitney_window_constant_bound
      (aux_scaledBracketBump_nonneg 2 ht x))
theorem aux_nonWhitney_tensor_correction_decay
    (f g h : ℝ → ℝ) (K P0 P1 Q0 Q1 : ℝ)
    (hK : 0 ≤ K) (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (hQ0 : 0 ≤ Q0) (hQ1 : 0 ≤ Q1) (v : RealPlane)
    (hf0 : |f v.1| ≤ K * P0) (hf1 : |f v.2| ≤ K * P1)
    (hg0 : |g v.1| ≤ K * Q0) (hg1 : |g v.2| ≤ K * Q1)
    (hh0 : |h v.1| ≤ K * Q0) (hh1 : |h v.2| ≤ K * Q1) :
    |tensorSquare (fun x => f x - g x) v -
        (tensorSquare f v - tensorSquare h v)| ≤
      K ^ 2 * ((P0 + Q0) * (P1 + Q1) + P0 * P1 + Q0 * Q1) := by
  have hKP0 : 0 ≤ K * P0 := mul_nonneg hK hP0
  have hKP1 : 0 ≤ K * P1 := mul_nonneg hK hP1
  have hKQ0 : 0 ≤ K * Q0 := mul_nonneg hK hQ0
  have hKQ1 : 0 ≤ K * Q1 := mul_nonneg hK hQ1
  have hfg₁ : |f v.1 - g v.1| ≤ |f v.1| + |g v.1| := by
    simpa using (abs_sub_le (f v.1) 0 (g v.1))
  have hfg₂ : |f v.2 - g v.2| ≤ |f v.2| + |g v.2| := by
    simpa using (abs_sub_le (f v.2) 0 (g v.2))
  have hfh : |f v.1 * f v.2 - h v.1 * h v.2| ≤
      |f v.1| * |f v.2| + |h v.1| * |h v.2| := by
    calc
      |f v.1 * f v.2 - h v.1 * h v.2| ≤
          |f v.1 * f v.2| + |h v.1 * h v.2| := by
        simpa using (abs_sub_le (f v.1 * f v.2) 0 (h v.1 * h v.2))
      _ = |f v.1| * |f v.2| + |h v.1| * |h v.2| := by
        rw [abs_mul, abs_mul]
  have hsum₁ : |f v.1| + |g v.1| ≤ K * P0 + K * Q0 :=
    add_le_add hf0 hg0
  have hsum₂ : |f v.2| + |g v.2| ≤ K * P1 + K * Q1 :=
    add_le_add hf1 hg1
  have hprod₀ : (|f v.1| + |g v.1|) * (|f v.2| + |g v.2|) ≤
      (K * P0 + K * Q0) * (K * P1 + K * Q1) :=
    mul_le_mul hsum₁ hsum₂ (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (add_nonneg hKP0 hKQ0)
  have hprod₁ : |f v.1| * |f v.2| ≤ (K * P0) * (K * P1) :=
    mul_le_mul hf0 hf1 (abs_nonneg _) hKP0
  have hprod₂ : |h v.1| * |h v.2| ≤ (K * Q0) * (K * Q1) :=
    mul_le_mul hh0 hh1 (abs_nonneg _) hKQ0
  unfold tensorSquare
  calc
    |(f v.1 - g v.1) * (f v.2 - g v.2) -
        (f v.1 * f v.2 - h v.1 * h v.2)| ≤
        |(f v.1 - g v.1) * (f v.2 - g v.2)| +
          |f v.1 * f v.2 - h v.1 * h v.2| := by
      calc
        _ ≤ |(f v.1 - g v.1) * (f v.2 - g v.2)| +
            |(0 : ℝ) - (f v.1 * f v.2 - h v.1 * h v.2)| :=
          by simpa using
            (abs_sub_le ((f v.1 - g v.1) * (f v.2 - g v.2)) (0 : ℝ)
              (f v.1 * f v.2 - h v.1 * h v.2))
        _ = _ := by rw [zero_sub, abs_neg]
    _ ≤ (|f v.1| + |g v.1|) * (|f v.2| + |g v.2|) +
          (|f v.1| * |f v.2| + |h v.1| * |h v.2|) := by
      rw [abs_mul]
      exact add_le_add
        (mul_le_mul hfg₁ hfg₂ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        hfh
    _ ≤ (K * P0 + K * Q0) * (K * P1 + K * Q1) +
          ((K * P0) * (K * P1) + (K * Q0) * (K * Q1)) := by
      exact add_le_add hprod₀ (add_le_add hprod₁ hprod₂)
    _ = K ^ 2 * ((P0 + Q0) * (P1 + Q1) + P0 * P1 + Q0 * Q1) := by ring
noncomputable def aux_nonWhitneyDecayConstant : ℝ :=
  2 * C_smoothDecay2 2 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 2)
theorem aux_nonWhitneyDecayConstant_nonneg :
    0 ≤ aux_nonWhitneyDecayConstant := by
  unfold aux_nonWhitneyDecayConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (by norm_num [C_smoothDecay2]))
    ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
theorem aux_nonWhitneyCorrection_decay_two
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) (v : RealPlane) :
    |aux_nonWhitneyCorrection phi0 phi1 a j v| ≤
      aux_nonWhitneyDecayConstant ^ 2 *
        ((scaledBracketBump 2 (a (j - 1)) v.1 + scaledBracketBump 2 (a j) v.1) *
          (scaledBracketBump 2 (a (j - 1)) v.2 + scaledBracketBump 2 (a j) v.2) +
          scaledBracketBump 2 (a (j - 1)) v.1 * scaledBracketBump 2 (a (j - 1)) v.2 +
          scaledBracketBump 2 (a j) v.1 * scaledBracketBump 2 (a j) v.2) := by
  change |tensorSquare (fun x =>
      aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x) v -
      (tensorSquare (aux_windowRescale phi0 (a (j - 1))) v -
        tensorSquare (aux_windowRescale phi0 (a j)) v)| ≤ _
  apply aux_nonWhitney_tensor_correction_decay
  · exact aux_nonWhitneyDecayConstant_nonneg
  · exact aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  · exact aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  · exact aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  · exact aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  · exact aux_nonWhitney_windowRescale_decay' phi0 hpair.1
      (aux_spacedSequence_pos ha (j - 1)) v.1
  · exact aux_nonWhitney_windowRescale_decay' phi0 hpair.1
      (aux_spacedSequence_pos ha (j - 1)) v.2
  · exact aux_nonWhitney_windowRescale_decay' phi1 hpair.2.1
      (aux_spacedSequence_pos ha j) v.1
  · exact aux_nonWhitney_windowRescale_decay' phi1 hpair.2.1
      (aux_spacedSequence_pos ha j) v.2
  · exact aux_nonWhitney_windowRescale_decay' phi0 hpair.1
      (aux_spacedSequence_pos ha j) v.1
  · exact aux_nonWhitney_windowRescale_decay' phi0 hpair.1
      (aux_spacedSequence_pos ha j) v.2
theorem aux_nonWhitney_scale_to_base (a : ℤ → ℝ) (ha : SpacedSequence a)
    (j : ℤ) (x : ℝ) :
    scaledBracketBump 2 (a j) x ≤
      4 * scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) x := by
  have hb : 0 < aux_nonWhitneyBase a j :=
    aux_spacedSequence_pos (aux_nonWhitneyBase_spaced a ha) _
  have heq : 4 * aux_nonWhitneyBase a j = a j := by
    unfold aux_nonWhitneyBase
    ring
  calc
    scaledBracketBump 2 (a j) x =
        scaledBracketBump 2 (4 * aux_nonWhitneyBase a j) x := by rw [heq]
    _ ≤ max (4 : ℝ) (4 : ℝ)⁻¹ * scaledBracketBump 2 (aux_nonWhitneyBase a j) x :=
      scaleEstimate x 4 (aux_nonWhitneyBase a j) (by norm_num) hb
    _ = 4 * scaledBracketBump 2 (aux_nonWhitneyBase a j) x := by norm_num
    _ = 4 * scaledBracketBumpReal 2 (aux_nonWhitneyBase a j) x := by
      rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
    _ ≤ 4 * scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) x :=
      mul_le_mul_of_nonneg_left
        (aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2
          (aux_nonWhitneyBase a j) x hb (by norm_num)) (by norm_num)
theorem aux_CuniPair_over_two_pi_one_le :
    1 ≤ C_uniPair / (2 * Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  apply (le_div_iff₀ hp).2
  have hp_le : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_lt_four]
  norm_num [C_uniPair]
  nlinarith
theorem aux_nonWhitneyDecayConstant_sq :
    aux_nonWhitneyDecayConstant ^ 2 =
      4 * C_smoothDecay2 2 ^ 2 *
        max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) := by
  have hr2 : 1 ≤ (C_uniPair / (2 * Real.pi)) ^ 2 :=
    one_le_pow₀ aux_CuniPair_over_two_pi_one_le
  have hr4 : 1 ≤ (C_uniPair / (2 * Real.pi)) ^ 4 :=
    one_le_pow₀ aux_CuniPair_over_two_pi_one_le
  unfold aux_nonWhitneyDecayConstant
  rw [max_eq_right hr2, max_eq_right hr4]
  ring
theorem aux_nonWhitney_four_bracket_terms_le
    (A0 A1 B0 B1 P0 P1 Q0 Q1 : ℝ)
    (_hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (_hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (hQ0 : 0 ≤ Q0) (hQ1 : 0 ≤ Q1)
    (hA0' : A0 ≤ 4 * P0) (hA1' : A1 ≤ 4 * P1)
    (hB0' : B0 ≤ 4 * Q0) (hB1' : B1 ≤ 4 * Q1) :
    (A0 + B0) * (A1 + B1) + A0 * A1 + B0 * B1 ≤
      32 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) := by
  have hsum0 : A0 + B0 ≤ 4 * P0 + 4 * Q0 := add_le_add hA0' hB0'
  have hsum1 : A1 + B1 ≤ 4 * P1 + 4 * Q1 := add_le_add hA1' hB1'
  have hprod0 : (A0 + B0) * (A1 + B1) ≤
      (4 * P0 + 4 * Q0) * (4 * P1 + 4 * Q1) :=
    mul_le_mul hsum0 hsum1 (add_nonneg hA1 hB1)
      (add_nonneg (mul_nonneg (by norm_num) hP0) (mul_nonneg (by norm_num) hQ0))
  have hprodA : A0 * A1 ≤ (4 * P0) * (4 * P1) :=
    mul_le_mul hA0' hA1' hA1 (mul_nonneg (by norm_num) hP0)
  have hprodB : B0 * B1 ≤ (4 * Q0) * (4 * Q1) :=
    mul_le_mul hB0' hB1' hB1 (mul_nonneg (by norm_num) hQ0)
  have hfour :
      (P0 + Q0) * (P1 + Q1) + P0 * P1 + Q0 * Q1 ≤
        2 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) := by
    calc
      (P0 + Q0) * (P1 + Q1) + P0 * P1 + Q0 * Q1 =
          2 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) -
            (P0 * Q1 + Q0 * P1) := by ring
      _ ≤ 2 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) :=
        sub_le_self _ (add_nonneg (mul_nonneg hP0 hQ1) (mul_nonneg hQ0 hP1))
  calc
    (A0 + B0) * (A1 + B1) + A0 * A1 + B0 * B1 ≤
        (4 * P0 + 4 * Q0) * (4 * P1 + 4 * Q1) +
          (4 * P0) * (4 * P1) + (4 * Q0) * (4 * Q1) := by
      exact add_le_add (add_le_add hprod0 hprodA) hprodB
    _ = 16 * ((P0 + Q0) * (P1 + Q1) + P0 * P1 + Q0 * Q1) := by ring
    _ ≤ 16 * (2 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1)) :=
      mul_le_mul_of_nonneg_left hfour (by norm_num)
    _ = 32 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) := by ring
noncomputable def aux_nonWhitneyCorrectionConstant : ℝ :=
  128 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) * C_smoothDecay2 2 ^ 2
theorem aux_nonWhitneyCorrectionConstant_pos :
    0 < aux_nonWhitneyCorrectionConstant := by
  unfold aux_nonWhitneyCorrectionConstant
  have hmax : 0 < max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact mul_pos (mul_pos (by norm_num) hmax) (by norm_num [C_smoothDecay2])
theorem aux_nonWhitneyCorrection_decay
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) (v : RealPlane) :
    |aux_nonWhitneyCorrection phi0 phi1 a j v| ≤
      aux_nonWhitneyCorrectionConstant *
        (scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.1 *
            scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.2 +
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.1 *
            scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.2 +
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.1 *
            scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.2 +
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.1 *
            scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.2) := by
  let P0 := scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.1
  let P1 := scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.2
  let Q0 := scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.1
  let Q1 := scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.2
  let A0 := scaledBracketBump 2 (a (j - 1)) v.1
  let A1 := scaledBracketBump 2 (a (j - 1)) v.2
  let B0 := scaledBracketBump 2 (a j) v.1
  let B1 := scaledBracketBump 2 (a j) v.2
  have hmain := aux_nonWhitneyCorrection_decay_two a ha phi0 phi1 hpair j v
  have hA0 : 0 ≤ A0 := aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  have hA1 : 0 ≤ A1 := aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  have hB0 : 0 ≤ B0 := aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  have hB1 : 0 ≤ B1 := aux_scaledBracketBump_nonneg 2 (aux_spacedSequence_pos ha _) _
  have hP0 : 0 ≤ P0 := aux_scaledBracketBumpReal_nonneg _ _ _
    (aux_spacedSequence_pos (aux_nonWhitneyPrev_spaced a ha) _)
  have hP1 : 0 ≤ P1 := aux_scaledBracketBumpReal_nonneg _ _ _
    (aux_spacedSequence_pos (aux_nonWhitneyPrev_spaced a ha) _)
  have hQ0 : 0 ≤ Q0 := aux_scaledBracketBumpReal_nonneg _ _ _
    (aux_spacedSequence_pos (aux_nonWhitneyBase_spaced a ha) _)
  have hQ1 : 0 ≤ Q1 := aux_scaledBracketBumpReal_nonneg _ _ _
    (aux_spacedSequence_pos (aux_nonWhitneyBase_spaced a ha) _)
  have hbracket : (A0 + B0) * (A1 + B1) + A0 * A1 + B0 * B1 ≤
      32 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) := by
    apply aux_nonWhitney_four_bracket_terms_le A0 A1 B0 B1 P0 P1 Q0 Q1
    · exact hA0
    · exact hA1
    · exact hB0
    · exact hB1
    · exact hP0
    · exact hP1
    · exact hQ0
    · exact hQ1
    · simpa [A0, P0, aux_nonWhitneyPrev] using
        aux_nonWhitney_scale_to_base a ha (j - 1) v.1
    · simpa [A1, P1, aux_nonWhitneyPrev] using
        aux_nonWhitney_scale_to_base a ha (j - 1) v.2
    · simpa [B0, Q0] using aux_nonWhitney_scale_to_base a ha j v.1
    · simpa [B1, Q1] using aux_nonWhitney_scale_to_base a ha j v.2
  calc
    |aux_nonWhitneyCorrection phi0 phi1 a j v| ≤
        aux_nonWhitneyDecayConstant ^ 2 * ((A0 + B0) * (A1 + B1) + A0 * A1 + B0 * B1) := by
      simpa [A0, A1, B0, B1] using hmain
    _ ≤ aux_nonWhitneyDecayConstant ^ 2 *
        (32 * (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1)) :=
      mul_le_mul_of_nonneg_left hbracket (sq_nonneg _)
    _ = aux_nonWhitneyCorrectionConstant *
        (P0 * P1 + P0 * Q1 + Q0 * P1 + Q0 * Q1) := by
      rw [aux_nonWhitneyDecayConstant_sq]
      unfold aux_nonWhitneyCorrectionConstant
      ring
theorem aux_nonWhitneyTriples_sum
    (a : ℤ → ℝ) (ha : SpacedSequence a) (j : ℤ) (v : RealPlane) :
    (∑ q ∈ aux_nonWhitneyTriples a ha,
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) =
      scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.1 *
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.2 +
        scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.1 *
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.2 +
        scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.1 *
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyPrev a j) v.2 +
        scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.1 *
          scaledBracketBumpReal (3 / 2 : ℝ) (aux_nonWhitneyBase a j) v.2 := by
  classical
  unfold aux_nonWhitneyTriples
  rw [Finset.sum_image]
  · simp only [aux_nonWhitneyTriple, Fin.isValue, W, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    simp
    ring
  · intro x _ y _ hxy
    exact aux_nonWhitneyTriple_injective a ha hxy
theorem aux_planeFourier_const_mul (c : ℝ) (M : RealPlane → ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (fun v => c * M v) xi = c * aux_planeFourier M xi := by
  unfold aux_planeFourier
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  push_cast
  rw [Circle.smul_def, Circle.smul_def]
  ring
theorem aux_fourierPlane_const_mul (c : ℝ) (M : RealPlane → ℝ)
    (xi : RealPlane) :
    aux_fourierPlane (fun v => c * M v) xi = c * aux_fourierPlane M xi := by
  unfold aux_fourierPlane
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  push_cast
  ring
noncomputable def aux_nonWhitneyData
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1)
    (hcancel : ∀ (j : ℤ) (xi : ℝ),
      aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0) :
    ReductionData where
  a := aux_nonWhitneyBase a
  a_spaced := aux_nonWhitneyBase_spaced a ha
  triples := aux_nonWhitneyTriples a ha
  triples_card := aux_nonWhitneyTriples_card a ha
  kernel := fun j v => aux_nonWhitneyCorrectionConstant⁻¹ *
    aux_nonWhitneyCorrection phi0 phi1 a j v
  kernel_memW0 := by
    intro j
    exact aux_memW0_const_mul_nonneg
      (aux_nonWhitneyCorrection_memW0 a ha phi0 phi1 j) _
      (inv_nonneg.mpr aux_nonWhitneyCorrectionConstant_pos.le)
  diagonal_cancellation := by
    intro j xi
    rw [aux_fourierPlane_const_mul]
    rw [hcancel]
    ring
  kernel_decay := by
    intro j v
    have hpoint := aux_nonWhitneyCorrection_decay a ha phi0 phi1 hpair j v
    rw [← aux_nonWhitneyTriples_sum a ha j v] at hpoint
    rw [abs_mul, abs_of_pos (inv_pos.mpr aux_nonWhitneyCorrectionConstant_pos)]
    calc
      aux_nonWhitneyCorrectionConstant⁻¹ *
          |aux_nonWhitneyCorrection phi0 phi1 a j v| ≤
          aux_nonWhitneyCorrectionConstant⁻¹ *
            (aux_nonWhitneyCorrectionConstant *
              ∑ q ∈ aux_nonWhitneyTriples a ha,
                scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
                  scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) :=
        mul_le_mul_of_nonneg_left hpoint
          (inv_nonneg.mpr aux_nonWhitneyCorrectionConstant_pos.le)
      _ = ∑ q ∈ aux_nonWhitneyTriples a ha,
          scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2) := by
        field_simp [ne_of_gt aux_nonWhitneyCorrectionConstant_pos]
theorem aux_plane_memW0 (M : RealPlane → ℝ) (hM : MemW0 M) :
    MemW0 (fun z : EuclideanSpace ℝ (Fin 2) => M (z 0, z 1)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] RealPlane :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hcomp : MemW0 (M ∘ e) :=
    aux_memW0_comp_continuousLinearEquiv hM e
  simpa [e, Function.comp_def] using hcomp
theorem aux_planeFourier_tensorSquare (f : ℝ → ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (tensorSquare f) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
        FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 1) := by
  unfold aux_planeFourier tensorSquare
  simpa using aux_fourier_tensor_two_eq f f xi
noncomputable def aux_nonWhitneySkipSequence (phi0 phi1 : SchwartzMap ℝ ℝ)
    (a : ℤ → ℝ) : KernelSequence 1 :=
  fun j => aux_liftPlaneKernel
    (tensorSquare (fun x => aux_windowRescale phi0 (a (2 * j)) x -
      aux_windowRescale phi1 (a (2 * j + 1)) x))
noncomputable def C_inductPositiveTermsReductionNonWhitneySkip (n : ℕ) : ℝ :=
  Real.rpow 2 (1 - Real.rpow 2 (2 - n)) *
    C_inductPositiveTermsReductionNonWhitney
structure WhitneyKernelData where
  kernel : RealPlane → ℝ
  /-- The Schwartz base kernel assumed in the Whitney reduction. -/
  kernel_schwartz : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ
  /-- Its coordinate realization agrees with `kernel`. -/
  kernel_schwartz_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
    kernel_schwartz u = kernel (u 0, u 1)
  kernel_memW0 : MemW0 kernel
  kernel_nonzero : kernel ≠ 0
  symmetric : ∀ v : RealPlane, kernel v = kernel (v.2, v.1)
  positive : ∀ g : ℝ → ℝ, Auto.aux_bounded g →
    0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * kernel v
  fourier_support :
    Function.support (aux_planeFourier kernel) ⊆
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
        v 1 ∈ aux_annulusOne 1 ((2 : ℝ) ^ 3)}
  diagonal_derivative : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
    ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier kernel (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1
  decay : ∀ v : RealPlane, |kernel v| ≤
    ∑ u : Fin 2,
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)
noncomputable def aux_planeRescale (t : ℝ) (Psi : RealPlane → ℝ) : RealPlane → ℝ :=
  fun v => t⁻¹ ^ 2 * Psi (t⁻¹ * v.1, t⁻¹ * v.2)
noncomputable def aux_whitneyAlpha (a : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then (2 : ℝ) ^ (-5 : ℤ) * a (k / 2)
  else (2 : ℝ) ^ (5 : ℤ) * a ((k - 1) / 2)
noncomputable def aux_whitneyTriple (a : ℤ → ℝ) (ha : SpacedSequence a)
    (u : Fin 2) : ReductionScaleTriple a where
  left := a
  right := a
  orientation := u
  left_spaced := ha
  right_spaced := ha
  left_distance := by
    apply aux_sequenceDistance_le_of_within
    intro j
    constructor <;> apply aux_spacedSequence_monotone ha <;> omega
  right_distance := by
    apply aux_sequenceDistance_le_of_within
    intro j
    constructor <;> apply aux_spacedSequence_monotone ha <;> omega
  left_le_base := fun _ => le_rfl
  right_le_base := fun _ => le_rfl
noncomputable def aux_whitneyTriples (a : ℤ → ℝ) (ha : SpacedSequence a) :
    Finset (ReductionScaleTriple a) := by
  classical
  exact Finset.univ.image (aux_whitneyTriple a ha)
theorem aux_whitneyTriples_card (a : ℤ → ℝ) (ha : SpacedSequence a) :
    (aux_whitneyTriples a ha).card ≤ 5 := by
  classical
  unfold aux_whitneyTriples
  calc
    (Finset.univ.image (aux_whitneyTriple a ha)).card ≤
        (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
    _ = 2 := by simp
    _ ≤ 5 := by omega
theorem aux_whitneyTriple_injective (a : ℤ → ℝ) (ha : SpacedSequence a) :
    Function.Injective (aux_whitneyTriple a ha) := by
  intro u v huv
  exact congrArg ReductionScaleTriple.orientation huv
theorem aux_whitneyTriples_sum (a : ℤ → ℝ) (ha : SpacedSequence a)
    (j : ℤ) (v : RealPlane) :
    (∑ q ∈ aux_whitneyTriples a ha,
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) =
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2) := by
  classical
  unfold aux_whitneyTriples
  rw [Finset.sum_image]
  · simp [aux_whitneyTriple]
  · intro x _ y _ hxy
    exact aux_whitneyTriple_injective a ha hxy
noncomputable def aux_whitneyData
    (a : ℤ → ℝ) (ha : SpacedSequence a) (M : ℤ → RealPlane → ℝ) (c : ℝ)
    (hc : 0 < c)
    (hM : ∀ j, MemW0 (M j))
    (hcancel : ∀ j xi, aux_fourierPlane (M j) (xi, -xi) = 0)
    (hdecay : ∀ j v, |M j v| ≤ c *
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2)) :
    ReductionData where
  a := a
  a_spaced := ha
  triples := aux_whitneyTriples a ha
  triples_card := aux_whitneyTriples_card a ha
  kernel := fun j v => c⁻¹ * M j v
  kernel_memW0 := by
    intro j
    exact aux_memW0_const_mul_nonneg (hM j) _ (inv_nonneg.mpr hc.le)
  diagonal_cancellation := by
    intro j xi
    rw [aux_fourierPlane_const_mul]
    rw [hcancel]
    ring
  kernel_decay := by
    intro j v
    have h := hdecay j v
    rw [aux_whitneyTriples_sum a ha j v]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
    calc
      c⁻¹ * |M j v| ≤ c⁻¹ * (c *
          ∑ u : Fin 2,
            scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
      _ = ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2) := by
        field_simp [ne_of_gt hc]
noncomputable def aux_whitneySequence (Psi : RealPlane → ℝ) (a : ℤ → ℝ) :
    KernelSequence 1 :=
  fun j => aux_liftPlaneKernel (aux_planeRescale (a j) Psi)
noncomputable def C_inductPositiveTermsReductionWhitneyGap (n : ℕ) : ℝ :=
  2 * C_inductPositiveTermsReductionNonWhitneySkip n +
    (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
      C_diagonalBandReduction
noncomputable def C_inductPositiveTermsReductionWhitney (n : ℕ) : ℝ :=
  11 * C_inductPositiveTermsReductionWhitneyGap n
noncomputable def aux_whitneyProductSequence (psi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    KernelSequence 1 :=
  fun j => aux_liftPlaneKernel
    (tensorSquare (aux_windowRescale psi (a j)))
noncomputable def C_inductPositiveTermsReductionWhitneyProduct (n : ℕ) : ℝ :=
  (2 : ℝ) ^ 12 * C_inductPositiveTermsReductionWhitney n
noncomputable def aux_whitneyProduct_zeta (psi : SchwartzMap ℝ ℝ) :
    SchwartzMap ℝ ℂ :=
  FourierTransform.fourier (SchwartzMap.postcompCLM Complex.ofRealCLM psi)
theorem aux_whitneyProduct_zeta_apply (psi : SchwartzMap ℝ ℝ) (x : ℝ) :
    aux_whitneyProduct_zeta psi x =
      FourierTransform.fourier (fun y : ℝ => (psi y : ℂ)) x := by
  rw [aux_whitneyProduct_zeta, SchwartzMap.fourier_coe]
  congr 1
theorem aux_whitneyProduct_ann3_compact :
    IsCompact (aux_annulusOne 1 ((2 : ℝ) ^ 3)) := by
  apply isCompact_Icc.of_isClosed_subset
  · change IsClosed {x : ℝ | 1 / ((2 : ℝ) ^ 3) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 3) * 1}
    exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  · intro x hx
    change 1 / ((2 : ℝ) ^ 3) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 3) * 1 at hx
    constructor
    · exact neg_le_of_abs_le (by norm_num at hx ⊢; exact hx.2)
    · exact le_of_abs_le (by norm_num at hx ⊢; exact hx.2)
noncomputable def aux_whitneyProduct_planeEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
noncomputable def aux_whitneyProduct_zetaTensorRaw (psi : SchwartzMap ℝ ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  fun u => aux_whitneyProduct_zeta psi (u 0) * aux_whitneyProduct_zeta psi (u 1)
theorem aux_whitneyProduct_zetaTensorRaw_compact (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    HasCompactSupport (aux_whitneyProduct_zetaTensorRaw psi) := by
  let K : Set ℝ := aux_annulusOne 1 ((2 : ℝ) ^ 3)
  let e := aux_whitneyProduct_planeEquiv
  have hK : IsCompact K := aux_whitneyProduct_ann3_compact
  have hK2 : IsCompact (e ⁻¹' (K ×ˢ K)) := by
    exact (e.toHomeomorph.isCompact_preimage).mpr (hK.prod hK)
  have hzero (x : ℝ) (hx : x ∉ K) : aux_whitneyProduct_zeta psi x = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    apply hx
    apply hsupport
    have heq : (aux_whitneyProduct_zeta psi : ℝ → ℂ) =
        FourierTransform.fourier (fun y : ℝ => (psi y : ℂ)) := by
      funext y
      exact aux_whitneyProduct_zeta_apply psi y
    rw [heq] at hmem
    exact hmem
  apply HasCompactSupport.intro hK2
  intro u hu
  have hu' : ¬ (u 0 ∈ K ∧ u 1 ∈ K) := by
    intro huu
    apply hu
    simp only [Set.mem_preimage, Set.mem_prod]
    exact huu
  rw [aux_whitneyProduct_zetaTensorRaw]
  by_cases h0 : u 0 ∈ K
  · have h1 : u 1 ∉ K := fun h1 => hu' ⟨h0, h1⟩
    rw [hzero (u 1) h1]
    ring
  · rw [hzero (u 0) h0]
    ring
theorem aux_whitneyProduct_zetaTensorRaw_smooth (psi : SchwartzMap ℝ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_whitneyProduct_zetaTensorRaw psi) := by
  unfold aux_whitneyProduct_zetaTensorRaw
  fun_prop
noncomputable def aux_whitneyProduct_zetaTensor (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
  (aux_whitneyProduct_zetaTensorRaw_compact psi hsupport).toSchwartzMap
    (aux_whitneyProduct_zetaTensorRaw_smooth psi)
theorem aux_whitneyProduct_zetaTensor_apply (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_whitneyProduct_zetaTensor psi hsupport u = aux_whitneyProduct_zetaTensorRaw psi u := rfl
noncomputable def aux_whitneyProduct_tensorSchwartzC (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
  FourierTransform.fourierInv (aux_whitneyProduct_zetaTensor psi hsupport)
theorem aux_whitneyProduct_tensorSchwartzC_apply (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_whitneyProduct_tensorSchwartzC psi hsupport u =
      (tensorSquare psi (u 0, u 1) : ℂ) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun z => (tensorSquare psi (z 0, z 1) : ℂ)
  have hfmem : MemW0 f := by
    exact aux_memW0_complex_ofReal_vanishing _
      (aux_plane_memW0 _
        (aux_memW0_tensorSquare psi (aux_schwartzMap_memW0_real psi)))
  have hf : Integrable f := aux_memW0_integrable_of_addHaar hfmem
  have hcont : Continuous f := by
    dsimp [f, tensorSquare]
    fun_prop
  have hhat : FourierTransform.fourier f = aux_whitneyProduct_zetaTensor psi hsupport := by
    funext z
    dsimp only [f, tensorSquare]
    have hcast : (fun q : EuclideanSpace ℝ (Fin 2) =>
        ((psi (q 0) * psi (q 1) : ℝ) : ℂ)) =
        fun q => (psi (q 0) : ℂ) * (psi (q 1) : ℂ) := by
      funext q
      norm_cast
    rw [hcast]
    rw [aux_fourier_tensor_two_eq]
    simp only [aux_whitneyProduct_zetaTensor_apply,
      aux_whitneyProduct_zetaTensorRaw, aux_whitneyProduct_zeta_apply]
  have hhatint : Integrable (FourierTransform.fourier f) := by
    rw [hhat]
    exact (aux_whitneyProduct_zetaTensor psi hsupport).integrable
  have hinv := hcont.fourierInv_fourier_eq hf hhatint
  change FourierTransform.fourierInv (aux_whitneyProduct_zetaTensor psi hsupport) u = f u
  rw [SchwartzMap.fourierInv_coe]
  rw [← hhat]
  exact congrFun hinv u
noncomputable def aux_whitneyProduct_tensorSchwartz (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ :=
  SchwartzMap.postcompCLM Complex.reCLM (aux_whitneyProduct_tensorSchwartzC psi hsupport)
theorem aux_whitneyProduct_tensorSchwartz_apply (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_whitneyProduct_tensorSchwartz psi hsupport u = tensorSquare psi (u 0, u 1) := by
  rw [aux_whitneyProduct_tensorSchwartz, SchwartzMap.postcompCLM_apply,
    aux_whitneyProduct_tensorSchwartzC_apply]
  simp
noncomputable def aux_whitneyProduct_productC : ℝ := (2 : ℝ) ^ (-12 : ℤ)
theorem aux_whitneyProduct_productC_pos : 0 < aux_whitneyProduct_productC := by
  exact zpow_pos (by norm_num) _
theorem aux_whitneyProduct_product_positive (psi : SchwartzMap ℝ ℝ)
    (g : ℝ → ℝ) (hg : aux_bounded g) :
    0 ≤ ∫ v : RealPlane,
      g v.1 * g v.2 * (aux_whitneyProduct_productC * tensorSquare psi v) := by
  rcases hg with ⟨hgmeas, hgbounded⟩
  rcases hgbounded.exists_norm_le with ⟨C, hC⟩
  have hgp : Integrable (fun x : ℝ => g x * psi x) := by
    have hraw : Integrable (fun x : ℝ => psi x * g x) := by
      refine psi.integrable.mul_bdd hgmeas.aestronglyMeasurable (c := C) ?_
      filter_upwards [] with x
      simpa [Real.norm_eq_abs] using hC (g x) ⟨x, rfl⟩
    simpa [mul_comm] using hraw
  let A : ℝ → ℝ := fun x => g x * psi x
  have hprod : Integrable (fun v : RealPlane => A v.1 * A v.2) := hgp.mul_prod hgp
  have hcalc :
      (∫ v : RealPlane,
        g v.1 * g v.2 * (aux_whitneyProduct_productC * tensorSquare psi v)) =
        aux_whitneyProduct_productC * (∫ x : ℝ, A x) ^ 2 := by
    have hfun : (fun v : RealPlane =>
        g v.1 * g v.2 * (aux_whitneyProduct_productC * tensorSquare psi v)) =
        fun v => aux_whitneyProduct_productC * (A v.1 * A v.2) := by
      funext v
      simp [A, tensorSquare]
      ring
    calc
      (∫ v : RealPlane,
        g v.1 * g v.2 * (aux_whitneyProduct_productC * tensorSquare psi v)) =
          aux_whitneyProduct_productC * ∫ v : RealPlane, A v.1 * A v.2 := by
            rw [hfun, integral_const_mul]
      _ = aux_whitneyProduct_productC * ((∫ x : ℝ, A x) * ∫ x : ℝ, A x) := by
            rw [show (∫ v : RealPlane, A v.1 * A v.2) =
                (∫ x : ℝ, A x) * ∫ x : ℝ, A x by
              simpa only [Measure.volume_eq_prod] using integral_prod_mul A A]
      _ = aux_whitneyProduct_productC * (∫ x : ℝ, A x) ^ 2 := by ring
  rw [hcalc]
  exact mul_nonneg aux_whitneyProduct_productC_pos.le (sq_nonneg _)
theorem aux_whitneyProduct_product_fourier_support (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    Function.support
      (aux_planeFourier (fun v => aux_whitneyProduct_productC * tensorSquare psi v)) ⊆
      {v : EuclideanSpace ℝ (Fin 2) |
        v 0 ∈ aux_annulusOne 1 ((2 : ℝ) ^ 3) ∧
        v 1 ∈ aux_annulusOne 1 ((2 : ℝ) ^ 3)} := by
  intro z hz
  have hne := Function.mem_support.mp hz
  rw [aux_planeFourier_const_mul, aux_planeFourier_tensorSquare] at hne
  have h0 : FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (z 0) ≠ 0 := by
    intro hzero
    simp [hzero] at hne
  have h1 : FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (z 1) ≠ 0 := by
    intro hzero
    simp [hzero] at hne
  exact ⟨hsupport (Function.mem_support.mpr h0),
    hsupport (Function.mem_support.mpr h1)⟩
theorem aux_whitneyProduct_diagonal_product_deriv_bound
    (F : ℝ → ℂ) (hF : ContDiff ℝ 2 F)
    (hbound : ∀ m : ℕ, m < 3 → ∀ x : ℝ,
      ‖iteratedDeriv m F x‖ ≤ 1)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (fun z : ℝ => F z * F (-z)) xi‖ ≤ 4 := by
  let G : ℝ → ℂ := fun z => F (-z)
  have hG : ContDiff ℝ 2 G := by
    dsimp [G]
    fun_prop
  have hGbound (q : ℕ) (hq : q < 3) (x : ℝ) :
      ‖iteratedDeriv q G x‖ ≤ 1 := by
    rw [show G = fun z => F (-z) by rfl, iteratedDeriv_comp_neg, norm_smul]
    have hsign : ‖(-1 : ℝ) ^ q‖ = 1 := by
      rw [norm_pow]
      norm_num
    rw [hsign, one_mul]
    exact hbound q hq (-x)
  have hAat : DifferentiableAt ℝ F xi :=
    (hF.differentiable (by norm_num)).differentiableAt
  have hBat : DifferentiableAt ℝ G xi :=
    (hG.differentiable (by norm_num)).differentiableAt
  have hA2at : ContDiffAt ℝ 2 F xi := hF.contDiffAt
  have hB2at : ContDiffAt ℝ 2 G xi := hG.contDiffAt
  have hA0 : ‖F xi‖ ≤ 1 := by
    simpa only [iteratedDeriv_zero] using hbound 0 (by omega) xi
  have hA1 : ‖deriv F xi‖ ≤ 1 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hbound 1 (by omega) xi
  have hA2 : ‖iteratedDeriv 2 F xi‖ ≤ 1 := hbound 2 (by omega) xi
  have hB0 : ‖G xi‖ ≤ 1 := by
    simpa only [iteratedDeriv_zero] using hGbound 0 (by omega) xi
  have hB1 : ‖deriv G xi‖ ≤ 1 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hGbound 1 (by omega) xi
  have hB2 : ‖iteratedDeriv 2 G xi‖ ≤ 1 := hGbound 2 (by omega) xi
  change ‖iteratedDeriv m (F * G) xi‖ ≤ 4
  interval_cases m
  · change ‖F xi * G xi‖ ≤ 4
    rw [norm_mul]
    calc
      ‖F xi‖ * ‖G xi‖ ≤ 1 * 1 := by gcongr
      _ ≤ 4 := by norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_mul hAat hBat]
    calc
      ‖deriv F xi * G xi + F xi * deriv G xi‖ ≤
          ‖deriv F xi * G xi‖ + ‖F xi * deriv G xi‖ := norm_add_le _ _
      _ = ‖deriv F xi‖ * ‖G xi‖ + ‖F xi‖ * ‖deriv G xi‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ ≤ 4 := by norm_num
  · rw [iteratedDeriv_mul hA2at hB2at]
    norm_num [Finset.sum_range_succ]
    calc
      ‖F xi * iteratedDeriv 2 G xi + 2 * deriv F xi * deriv G xi +
          iteratedDeriv 2 F xi * G xi‖ ≤
          ‖F xi * iteratedDeriv 2 G xi‖ + ‖2 * deriv F xi * deriv G xi‖ +
            ‖iteratedDeriv 2 F xi * G xi‖ := by
              calc
                _ ≤ ‖F xi * iteratedDeriv 2 G xi + 2 * deriv F xi * deriv G xi‖ +
                    ‖iteratedDeriv 2 F xi * G xi‖ := norm_add_le _ _
                _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖F xi‖ * ‖iteratedDeriv 2 G xi‖ +
          2 * ‖deriv F xi‖ * ‖deriv G xi‖ +
          ‖iteratedDeriv 2 F xi‖ * ‖G xi‖ := by
            norm_num [norm_mul]
      _ ≤ 1 * 1 + 2 * 1 * 1 + 1 * 1 := by gcongr
      _ ≤ 4 := by norm_num
theorem aux_whitneyProduct_product_diagonal_derivative (psi : SchwartzMap ℝ ℝ)
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (fun z : ℝ => aux_planeFourier
        (fun v => aux_whitneyProduct_productC * tensorSquare psi v)
        (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1 := by
  let F : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))
  have hF : ContDiff ℝ 2 F := by
    let psiC : SchwartzMap ℝ ℂ :=
      SchwartzMap.postcompCLM Complex.ofRealCLM psi
    have hs : ContDiff ℝ 2 (FourierTransform.fourier psiC : ℝ → ℂ) :=
      (FourierTransform.fourier psiC).smooth 2
    have hpsiC : (psiC : ℝ → ℂ) = fun y : ℝ => (psi y : ℂ) := by
      funext y
      simp [psiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hpsiC] at hs
    exact hs
  have hbound : ∀ q : ℕ, q < 3 → ∀ x : ℝ,
      ‖iteratedDeriv q F x‖ ≤ 1 := by
    intro q hq x
    exact hderiv q hq x
  have hformula :
      (fun z : ℝ => aux_planeFourier
        (fun v => aux_whitneyProduct_productC * tensorSquare psi v)
        (WithLp.toLp 2 ![z, -z])) =
      fun z => (aux_whitneyProduct_productC : ℂ) * (F z * F (-z)) := by
    funext z
    rw [aux_planeFourier_const_mul, aux_planeFourier_tensorSquare]
    rfl
  rw [hformula, iteratedDeriv_const_mul_field]
  rw [norm_mul, Complex.norm_real]
  have hprod := aux_whitneyProduct_diagonal_product_deriv_bound F hF hbound m hm xi
  calc
    |aux_whitneyProduct_productC| * ‖iteratedDeriv m (fun z : ℝ => F z * F (-z)) xi‖ ≤
        aux_whitneyProduct_productC * 4 := by
          rw [abs_of_pos aux_whitneyProduct_productC_pos]
          exact mul_le_mul_of_nonneg_left hprod aux_whitneyProduct_productC_pos.le
    _ ≤ 1 := by
      norm_num [aux_whitneyProduct_productC]
theorem aux_whitneyProduct_psi_decay (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1)
    (x : ℝ) :
    |psi x| ≤ (2 : ℝ) ^ 6 * bracketBump x ^ 2 := by
  let q : ℝ → ℂ := FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))
  have hqCont : ContDiff ℝ 2 q := by
    let psiC : SchwartzMap ℝ ℂ :=
      SchwartzMap.postcompCLM Complex.ofRealCLM psi
    have hs : ContDiff ℝ 2 (FourierTransform.fourier psiC : ℝ → ℂ) :=
      (FourierTransform.fourier psiC).smooth 2
    have hpsiC : (psiC : ℝ → ℂ) = fun y : ℝ => (psi y : ℂ) := by
      funext y
      simp [psiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hpsiC] at hs
    exact hs
  have hqSupp : tsupport q ⊆ Set.Icc (-((2 : ℝ) ^ 3)) ((2 : ℝ) ^ 3) := by
    apply closure_minimal
    · intro xi hxi
      have hx := hsupp hxi
      change 1 / ((2 : ℝ) ^ 3) ≤ |xi| ∧ |xi| ≤ ((2 : ℝ) ^ 3) * 1 at hx
      exact abs_le.mp (by simpa using hx.2)
    · exact isClosed_Icc
  have hqzero : ∀ xi : ℝ, ‖q xi‖ ≤ 1 := by
    intro xi
    by_cases hxi : xi ∈ Set.Icc (-((2 : ℝ) ^ 3)) ((2 : ℝ) ^ 3)
    · dsimp [q]
      simpa only [iteratedDeriv_zero] using hderiv 0 (by omega) xi
    · have hqSupp' : Function.support q ⊆
          Set.Icc (-((2 : ℝ) ^ 3)) ((2 : ℝ) ^ 3) :=
        (subset_tsupport _).trans hqSupp
      have hzero : q xi = 0 := by
        apply Function.notMem_support.mp
        intro hqxi
        exact hxi (hqSupp' hqxi)
      rw [hzero, norm_zero]
      norm_num
  have hfac : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 ≤ 1 := by
    have hbase : (2 * Real.pi)⁻¹ ≤ 1 := by
      exact (le_of_lt aux_inv_two_pi_lt_sixth).trans (by norm_num)
    exact pow_le_one₀ (by positivity) hbase
  have hqNth : ∀ xi : ℝ,
      ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * ‖iteratedDeriv 2 q xi‖ ≤ 1 := by
    intro xi
    have hderiv' : ‖iteratedDeriv 2 q xi‖ ≤ 1 := by
      dsimp [q]
      exact hderiv 2 (by omega) xi
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * ‖iteratedDeriv 2 q xi‖ ≤
          1 * ‖iteratedDeriv 2 q xi‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      _ = ‖iteratedDeriv 2 q xi‖ := one_mul _
      _ ≤ 1 := hderiv'
  have hqCompact : HasCompactSupport q :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hqSupp
  have hphiCont : Continuous (fun y : ℝ => (psi y : ℂ)) :=
    Complex.ofRealCLM.continuous.comp psi.continuous
  have hphiInt : Integrable (fun y : ℝ => (psi y : ℂ)) := psi.integrable.ofReal
  have hqInt : Integrable q := hqCont.continuous.integrable_of_hasCompactSupport hqCompact
  have hinv : FourierTransformInv.fourierInv q = fun y : ℝ => (psi y : ℂ) := by
    dsimp [q]
    exact hphiCont.fourierInv_fourier_eq hphiInt hqInt
  have hqBounded : BddAbove (Set.range fun xi : ℝ => ‖q xi‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨xi, rfl⟩
    exact hqzero xi
  have hqscale : 0 < ((2 * Real.pi)⁻¹ : ℝ) ^ 2 := by positivity
  have hdBounded : BddAbove (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖) := by
    refine ⟨1 / ((2 * Real.pi)⁻¹ : ℝ) ^ 2, ?_⟩
    rintro _ ⟨xi, rfl⟩
    apply (le_div_iff₀ hqscale).2
    calc
      ‖iteratedDeriv 2 q xi‖ * ((2 * Real.pi)⁻¹ : ℝ) ^ 2 =
          ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * ‖iteratedDeriv 2 q xi‖ := by ring
      _ ≤ 1 := hqNth xi
  have hqSup : sSup (Set.range fun xi : ℝ => ‖q xi‖) ≤ 1 := by
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    exact hqzero xi
  have hdSupScaled : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖) ≤ 1 := by
    have hdSup : sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖) ≤
        1 / ((2 * Real.pi)⁻¹ : ℝ) ^ 2 := by
      apply csSup_le
      · exact Set.range_nonempty _
      rintro _ ⟨xi, rfl⟩
      apply (le_div_iff₀ hqscale).2
      calc
        ‖iteratedDeriv 2 q xi‖ * ((2 * Real.pi)⁻¹ : ℝ) ^ 2 =
            ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * ‖iteratedDeriv 2 q xi‖ := by ring
        _ ≤ 1 := hqNth xi
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖) ≤
          ((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
            (1 / ((2 * Real.pi)⁻¹ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdSup hqscale.le
      _ = 1 := by field_simp [ne_of_gt hqscale]
  have hmax : max (sSup (Set.range fun xi : ℝ => ‖q xi‖))
      (((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
        sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖)) ≤ 1 :=
    max_le hqSup hdSupScaled
  have hvol : (volume (tsupport q)).toReal ≤ (2 : ℝ) ^ 4 := by
    have hmeasure : volume (tsupport q) ≤
        volume (Set.Icc (-((2 : ℝ) ^ 3)) ((2 : ℝ) ^ 3)) :=
      MeasureTheory.measure_mono hqSupp
    have hfinite : volume (Set.Icc (-((2 : ℝ) ^ 3)) ((2 : ℝ) ^ 3)) ≠ ⊤ := by
      rw [Real.volume_Icc]
      norm_num
    calc
      (volume (tsupport q)).toReal ≤
          (volume (Set.Icc (-((2 : ℝ) ^ 3)) ((2 : ℝ) ^ 3))).toReal :=
        ENNReal.toReal_mono hfinite hmeasure
      _ = (2 : ℝ) ^ 4 := by
        rw [Real.volume_Icc]
        norm_num
  have hdecay := (smoothDecay2 2 (by omega) q hqCont hqCompact).2 x
  rw [hinv] at hdecay
  change |psi x| ≤ (2 : ℝ) ^ 6 * bracketBump x ^ 2
  rw [Complex.norm_real] at hdecay
  have hbracket : 0 ≤ bracketBump x ^ 2 := by positivity
  have hCsmooth : 0 ≤ C_smoothDecay2 2 := by norm_num [C_smoothDecay2]
  have hfirst : C_smoothDecay2 2 *
      max (sSup (Set.range fun xi : ℝ => ‖q xi‖))
        (((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖)) ≤
        C_smoothDecay2 2 * 1 :=
    mul_le_mul_of_nonneg_left hmax hCsmooth
  have hsecond : (C_smoothDecay2 2 *
      max (sSup (Set.range fun xi : ℝ => ‖q xi‖))
        (((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖))) *
        (volume (tsupport q)).toReal ≤
      (C_smoothDecay2 2 * 1) * (2 : ℝ) ^ 4 :=
    mul_le_mul hfirst hvol ENNReal.toReal_nonneg (mul_nonneg hCsmooth zero_le_one)
  calc
    |psi x| ≤ C_smoothDecay2 2 *
        max (sSup (Set.range fun xi : ℝ => ‖q xi‖))
          (((2 * Real.pi)⁻¹ : ℝ) ^ 2 *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖)) *
          (volume (tsupport q)).toReal * bracketBump x ^ 2 := hdecay
    _ ≤ C_smoothDecay2 2 * 1 * ((2 : ℝ) ^ 4) * bracketBump x ^ 2 := by
      exact mul_le_mul_of_nonneg_right hsecond hbracket
    _ = (2 : ℝ) ^ 6 * bracketBump x ^ 2 := by
      norm_num [C_smoothDecay2]
theorem aux_whitneyProduct_bracket_sq_eq_scaled_two (x : ℝ) :
    bracketBump x ^ 2 = scaledBracketBumpReal 2 1 x := by
  unfold bracketBump scaledBracketBumpReal
  norm_num only [inv_one, one_mul]
  calc
    (1 + |x|)⁻¹ ^ 2 = ((1 + |x|) ^ 2)⁻¹ := inv_pow _ _
    _ = (Real.rpow (1 + |x|) (2 : ℝ))⁻¹ :=
      congrArg Inv.inv (Real.rpow_natCast (1 + |x|) 2).symm
    _ = Real.rpow (1 + |x|) (-(2 : ℝ)) :=
      (Real.rpow_neg (by positivity) _).symm
theorem aux_whitneyProduct_bracket_sq_le_scaled_three_halves (x : ℝ) :
    bracketBump x ^ 2 ≤ scaledBracketBumpReal (3 / 2 : ℝ) 1 x := by
  rw [aux_whitneyProduct_bracket_sq_eq_scaled_two]
  exact aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 1 x
    (by norm_num) (by norm_num)
theorem aux_whitneyProduct_product_decay (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1)
    (v : RealPlane) :
    |aux_whitneyProduct_productC * tensorSquare psi v| ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
  have h0 := aux_whitneyProduct_psi_decay psi hsupp hderiv v.1
  have h1 := aux_whitneyProduct_psi_decay psi hsupp hderiv v.2
  have hb0 : 0 ≤ bracketBump v.1 ^ 2 := by positivity
  have hb1 : 0 ≤ bracketBump v.2 ^ 2 := by positivity
  have hterm0 : bracketBump v.1 ^ 2 * bracketBump v.2 ^ 2 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) 1 v.1 *
        scaledBracketBumpReal (3 / 2 : ℝ) 1 v.2 := by
    exact mul_le_mul (aux_whitneyProduct_bracket_sq_le_scaled_three_halves v.1)
      (aux_whitneyProduct_bracket_sq_le_scaled_three_halves v.2)
      hb1 (aux_scaledBracketBumpReal_nonneg _ _ _ (by norm_num))
  have hterm1nonneg : 0 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (1 : Fin 2) v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (1 : Fin 2) v).2) :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ (by norm_num))
      (aux_scaledBracketBumpReal_nonneg _ _ _ (by norm_num))
  rw [abs_mul, abs_of_pos aux_whitneyProduct_productC_pos, tensorSquare, abs_mul]
  calc
    aux_whitneyProduct_productC * (|psi v.1| * |psi v.2|) ≤
        aux_whitneyProduct_productC *
          (((2 : ℝ) ^ 6 * bracketBump v.1 ^ 2) *
            ((2 : ℝ) ^ 6 * bracketBump v.2 ^ 2)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul h0 h1 (abs_nonneg _) (mul_nonneg (by positivity) hb0)
          · exact aux_whitneyProduct_productC_pos.le
    _ = bracketBump v.1 ^ 2 * bracketBump v.2 ^ 2 := by
          norm_num [aux_whitneyProduct_productC]
          ring
    _ ≤ scaledBracketBumpReal (3 / 2 : ℝ) 1 v.1 *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 v.2 := hterm0
    _ = scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (0 : Fin 2) v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W (0 : Fin 2) v).2) := by
          simp [W]
    _ ≤ ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2) := by
          rw [Fin.sum_univ_two]
          exact le_add_of_nonneg_right hterm1nonneg
noncomputable def aux_whitneyProduct_productData (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1)
    (hpsi : psi ≠ 0) : WhitneyKernelData where
  kernel := fun v => aux_whitneyProduct_productC * tensorSquare psi v
  kernel_schwartz := aux_whitneyProduct_productC • aux_whitneyProduct_tensorSchwartz psi hsupport
  kernel_schwartz_eq := by
    intro u
    rw [smul_apply, aux_whitneyProduct_tensorSchwartz_apply]
    simp [smul_eq_mul]
  kernel_memW0 := by
    exact aux_memW0_const_mul_nonneg
      (aux_memW0_tensorSquare psi (aux_schwartzMap_memW0_real psi))
      aux_whitneyProduct_productC aux_whitneyProduct_productC_pos.le
  kernel_nonzero := by
    intro hzero
    apply hpsi
    ext x
    have hx : aux_whitneyProduct_productC * (psi x * psi x) = 0 := by
      simpa [tensorSquare] using congrFun hzero (x, x)
    have hsq : psi x * psi x = 0 :=
      (mul_eq_zero.mp hx).resolve_left aux_whitneyProduct_productC_pos.ne'
    exact mul_self_eq_zero.mp hsq
  symmetric := by
    intro v
    simp [tensorSquare, mul_comm]
  positive := by
    intro g hg
    exact aux_whitneyProduct_product_positive psi g hg
  fourier_support := aux_whitneyProduct_product_fourier_support psi hsupport
  diagonal_derivative := aux_whitneyProduct_product_diagonal_derivative psi hderiv
  decay := aux_whitneyProduct_product_decay psi hsupport hderiv
noncomputable def aux_tensorWhitneyData
    (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (c : ℝ) (hc : 0 < c) (hpsi : psi ≠ 0)
    (hdiag : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ => aux_planeFourier (fun v => c * tensorSquare psi v)
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1)
    (hdecay : ∀ v : RealPlane,
      |c * tensorSquare psi v| ≤
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) 1 ((W u v).2)) :
    WhitneyKernelData where
  kernel := fun v => c * tensorSquare psi v
  kernel_schwartz := c • aux_whitneyProduct_tensorSchwartz psi hsupport
  kernel_schwartz_eq := by
    intro u
    rw [smul_apply, aux_whitneyProduct_tensorSchwartz_apply]
    simp [smul_eq_mul]
  kernel_memW0 := by
    exact aux_memW0_const_mul_nonneg
      (aux_memW0_tensorSquare psi (aux_schwartzMap_memW0_real psi)) c hc.le
  kernel_nonzero := by
    intro hzero
    apply hpsi
    ext x
    have hx : c * (psi x * psi x) = 0 := by
      simpa [tensorSquare] using congrFun hzero (x, x)
    have hsq : psi x * psi x = 0 :=
      (mul_eq_zero.mp hx).resolve_left hc.ne'
    exact mul_self_eq_zero.mp hsq
  symmetric := by
    intro v
    simp [tensorSquare, mul_comm]
  positive := by
    intro g hg
    let p : ℝ := aux_whitneyProduct_productC
    have hp : 0 < p := aux_whitneyProduct_productC_pos
    have hbase : 0 ≤ ∫ v : RealPlane,
        g v.1 * g v.2 * (p * tensorSquare psi v) := by
      exact aux_whitneyProduct_product_positive psi g hg
    have hfun : (fun v : RealPlane =>
        g v.1 * g v.2 * (c * tensorSquare psi v)) =
        fun v => (c / p) * (g v.1 * g v.2 * (p * tensorSquare psi v)) := by
      funext v
      field_simp [hp.ne']
    rw [hfun, integral_const_mul]
    exact mul_nonneg (div_nonneg hc.le hp.le) hbase
  fourier_support := by
    intro z hz
    have hne := Function.mem_support.mp hz
    rw [aux_planeFourier_const_mul, aux_planeFourier_tensorSquare] at hne
    have h0 : FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (z 0) ≠ 0 := by
      intro hzero
      simp [hzero] at hne
    have h1 : FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (z 1) ≠ 0 := by
      intro hzero
      simp [hzero] at hne
    exact ⟨hsupport (Function.mem_support.mpr h0),
      hsupport (Function.mem_support.mpr h1)⟩
  diagonal_derivative := hdiag
  decay := hdecay
end
end Auto


