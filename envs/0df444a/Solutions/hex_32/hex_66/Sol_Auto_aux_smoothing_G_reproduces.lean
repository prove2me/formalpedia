-- Prove2me | solution 1 for Auto.aux_smoothing_G_reproduces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:15:42.318546+00:00
-- url     : https://prove2.me/submissions/f49aa776-490d-4318-8652-c88dbb544c73

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_realConvolution
      (fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun y ↦ b.phi0 y) x - b.phi0 x)
      (aux_realRescaled (1 / 4 : ℝ) (fun y ↦ b.phi0 y)) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun y ↦ b.phi0 y) x - b.phi0 x := by
  let I : ℝ → ℝ := aux_indicator (Set.Ico 0 1)
  let K : ℝ → ℝ := fun x ↦ b.phi0 x
  let G : ℝ → ℝ := fun x ↦ aux_realConvolution I K x - K x
  let R : ℝ → ℝ := aux_realRescaled (1 / 4 : ℝ) K
  let gc : ℝ → ℂ := fun x ↦ (G x : ℂ)
  let rc : ℝ → ℂ := fun x ↦ (R x : ℂ)
  let H : ℝ → ℂ := gc ⋆[ContinuousLinearMap.mul ℂ ℂ] rc
  have hI : Integrable I := by simpa [I] using aux_smoothing_indicator_Ico_integrable
  have hK : Integrable K := by simpa [K] using b.phi0.integrable
  have hR : Integrable R := by
    dsimp [R, aux_realRescaled]
    convert ((b.phi0.integrable.comp_mul_left'
      (by norm_num : ((1 / 4 : ℝ)⁻¹) ≠ 0)).const_mul ((1 / 4 : ℝ)⁻¹)) using 1
    funext x
    simp [K, aux_realRescaled]
  have hIK : Integrable (aux_realConvolution I K) :=
    hI.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK
  have hG : Integrable G := hIK.sub hK
  have hgc : Integrable gc := by
    change Integrable (fun x ↦ (G x : ℂ))
    exact hG.ofReal
  have hrc : Integrable rc := by
    change Integrable (fun x ↦ (R x : ℂ))
    exact hR.ofReal
  have hH : Integrable H :=
    hgc.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hrc
  have hKC : Continuous K := by simpa [K] using b.phi0.continuous
  have hKBound : BddAbove (Set.range fun x ↦ ‖K x‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 b.phi0, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [K, Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ b.phi0 x
  have hGcCont : Continuous gc := by
    change Continuous (fun x ↦ ((aux_realConvolution I K x - K x : ℝ) : ℂ))
    apply Complex.ofRealCLM.continuous.comp
    exact (BddAbove.continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ) hKBound hI hKC).sub hKC
  have hRC : Continuous R := by
    apply aux_char_realRescaled_continuous
    exact hKC
  have hrcBound : BddAbove (Set.range fun x ↦ ‖rc x‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 b.phi0 * (1 / 4 : ℝ)⁻¹, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [rc, R, K, Complex.norm_real, Real.norm_eq_abs] using
      aux_bumpBasic_rescale_abs_le (fun y ↦ b.phi0 y)
        (SchwartzMap.seminorm ℝ 0 0 b.phi0)
        (fun y ↦ by simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ b.phi0 y)
        (1 / 4 : ℝ) x (by norm_num)
  have hHC : Continuous H := by
    refine BddAbove.continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) hrcBound hgc ?_
    exact Complex.ofRealCLM.continuous.comp hRC
  have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  have hFG_formula (xi : ℝ) :
      FourierTransform.fourier gc xi =
        (FourierTransform.fourier (fun x ↦ (I x : ℂ)) xi - 1) *
          FourierTransform.fourier (fun x ↦ (K x : ℂ)) xi := by
    calc
      FourierTransform.fourier gc xi =
          FourierTransform.fourier (fun x ↦ (aux_realConvolution I K x : ℂ)) xi -
            FourierTransform.fourier (fun x ↦ (K x : ℂ)) xi := by
        rw [show gc = fun x ↦
          ((aux_realConvolution I K x - K x : ℝ) : ℂ) by rfl,
          aux_bumpBasic_fourier_sub_of_integrable _ _ hIK hK]
      _ = FourierTransform.fourier (fun x ↦ (I x : ℂ)) xi *
            FourierTransform.fourier (fun x ↦ (K x : ℂ)) xi -
            FourierTransform.fourier (fun x ↦ (K x : ℂ)) xi := by
        rw [show (fun x ↦ (aux_realConvolution I K x : ℂ)) =
          ((fun y ↦ (I y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            (fun y ↦ (K y : ℂ))) by
            funext x
            exact aux_smoothing_realConvolution_complex I K x]
        exact congrArg (fun z : ℂ ↦ z - FourierTransform.fourier (fun x ↦ (K x : ℂ)) xi)
          (Real.fourier_mul_convolution_eq (R := ℂ)
            (f₁ := fun x ↦ (I x : ℂ)) (f₂ := fun x ↦ (K x : ℂ))
            hI.ofReal hK.ofReal xi)
      _ = _ := by ring
  have hFGsupp : Function.support (FourierTransform.fourier gc) ⊆
      Set.Icc (-1 : ℝ) 1 := by
    intro xi hxi
    by_contra hx
    apply (Function.mem_support.mp hxi)
    rw [hFG_formula]
    have hzero : FourierTransform.fourier (fun x ↦ (K x : ℂ)) xi = 0 := by
      by_contra hnonzero
      apply hx
      simpa [K] using hwin.2.2.1 (Function.mem_support.mpr hnonzero)
    rw [hzero]
    ring
  have hFGcont : Continuous (FourierTransform.fourier gc) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgc
  have hFGcompact : HasCompactSupport (FourierTransform.fourier gc) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    exact hFGsupp
  have hFGint : Integrable (FourierTransform.fourier gc) :=
    hFGcont.integrable_of_hasCompactSupport hFGcompact
  have hFH_eq : FourierTransform.fourier H = FourierTransform.fourier gc := by
    funext xi
    rw [show H = gc ⋆[ContinuousLinearMap.mul ℂ ℂ] rc by rfl,
      Real.fourier_mul_convolution_eq hgc hrc,
      show rc = fun x ↦ (aux_realRescaled (1 / 4 : ℝ) K x : ℂ) by rfl,
      aux_bumpBasic_rescale_fourier (1 / 4 : ℝ) (by norm_num)]
    by_cases hzero : FourierTransform.fourier gc xi = 0
    · rw [hzero]
      ring
    have hmem := hFGsupp (Function.mem_support.mpr hzero)
    have hone := hwin.2.2.2.1 ((1 / 4 : ℝ) * xi)
      (by constructor <;> nlinarith [hmem.1, hmem.2])
    change FourierTransform.fourier gc xi *
        FourierTransform.fourier (fun x ↦ (K x : ℂ)) ((1 / 4 : ℝ) * xi) = _
    simpa [K] using congrArg (fun z : ℂ ↦ FourierTransform.fourier gc xi * z) hone
  have hFHint : Integrable (FourierTransform.fourier H) := by
    rw [hFH_eq]
    exact hFGint
  change aux_realConvolution G R = G
  funext x
  apply Complex.ofReal_injective
  rw [aux_smoothing_realConvolution_complex]
  change H x = gc x
  calc
    H x = FourierTransformInv.fourierInv (FourierTransform.fourier H) x :=
      congrFun (hHC.fourierInv_fourier_eq hH hFHint).symm x
    _ = FourierTransformInv.fourierInv (FourierTransform.fourier gc) x := by rw [hFH_eq]
    _ = gc x := congrFun (hGcCont.fourierInv_fourier_eq hgc hFGint) x
end Auto
