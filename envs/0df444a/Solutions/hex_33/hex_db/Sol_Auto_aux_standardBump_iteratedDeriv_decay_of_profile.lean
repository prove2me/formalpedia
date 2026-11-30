-- Prove2me | solution 1 for Auto.aux_standardBump_iteratedDeriv_decay_of_profile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:11.187465+00:00
-- url     : https://prove2.me/submissions/bb671d7a-0c81-4891-8002-070785830cc1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
public import Theorems.hex_da.hex_42.Thm_Auto_aux_standardBumpFinite_tendstoUniformly
public import Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_06.hex_31.Thm_Auto_aux_iteratedDeriv_fourierInv
public import Theorems.hex_40.hex_5c.Thm_Auto_aux_fourierProfile_decay_zero
public import Theorems.hex_74.hex_d5.Thm_Auto_aux_fourierProfile_decay_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N : ℕ)
    (hcont : ContDiff ℝ N
      (fun xi : ℝ => (2 * Real.pi * Complex.I * (xi : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) xi))
    (hprofile : ∀ k : ℕ, k ≤ N → ∀ xi : ℝ,
      ‖iteratedDeriv k
        (fun u : ℝ => (2 * Real.pi * Complex.I * (u : ℂ)) ^ m *
          FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
        C_standardBumpPropertiesTilde m N) (x : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => (standardBump x : ℂ)) x‖ ≤
      C_standardBumpProperties m N * bracketBump x ^ N := by
  let phi : ℝ → ℂ := fun x : ℝ => (standardBump x : ℂ)
  let hat : ℝ → ℂ := FourierTransform.fourier phi
  let g : ℝ → ℂ := fun xi : ℝ =>
    (2 * Real.pi * Complex.I * (xi : ℂ)) ^ m * hat xi
  obtain ⟨_, hhatSuppFun, _⟩ := standardBumpProperties_fourierShape
  have hhatSupp : tsupport hat ⊆ Set.Icc (-1 : ℝ) 1 := by
    change tsupport (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) 1
    exact closure_minimal hhatSuppFun isClosed_Icc
  have hhatCompact : HasCompactSupport hat :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hhatSupp
  have hhatContDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) hat := by
    simpa only [hat, phi] using aux_standardBumpComplex_fourier_contDiff
  have hhatCont : Continuous hat := hhatContDiff.continuous
  have hhatInt : Integrable hat :=
    hhatCont.integrable_of_hasCompactSupport hhatCompact
  have hmom (n : ℕ) (hn : n ≤ m) : Integrable (fun xi : ℝ => xi ^ n • hat xi) := by
    apply ((continuous_id.pow n).smul hhatCont).integrable_of_hasCompactSupport
    apply hhatCompact.mono
    intro xi hxi
    rw [Function.mem_support] at hxi ⊢
    intro hzero
    apply hxi
    simp [hzero]
  have hphiCont : Continuous phi := by
    dsimp [phi]
    exact Complex.continuous_ofReal.comp
      (aux_standardBumpFinite_tendstoUniformly.continuous
        (Filter.Frequently.of_forall fun n => aux_continuous_standardBumpFinite n))
  have hphiInt : Integrable phi := by
    change Integrable (fun x : ℝ => (standardBump x : ℂ))
    exact aux_integrable_standardBump.ofReal
  have hInv : FourierTransformInv.fourierInv hat = phi := by
    dsimp [hat]
    exact hphiCont.fourierInv_fourier_eq hphiInt hhatInt
  have hderiv (z : ℝ) : iteratedDeriv m phi z =
      FourierTransformInv.fourierInv g z := by
    rw [← hInv]
    simpa only [g] using aux_iteratedDeriv_fourierInv m hat hmom z
  have hgSupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 1 := by
    change tsupport (fun xi : ℝ =>
      (2 * Real.pi * Complex.I * (xi : ℂ)) ^ m * hat xi) ⊆ Set.Icc (-1 : ℝ) 1
    exact tsupport_mul_subset_right.trans hhatSupp
  have hgCont : ContDiff ℝ N g := by
    simpa only [g, hat, phi] using hcont
  have hgProfile : ∀ k : ℕ, k ≤ N → ∀ xi : ℝ,
      ‖iteratedDeriv k g xi‖ ≤ C_standardBumpPropertiesTilde m N := by
    simpa only [g, hat, phi] using hprofile
  rw [show (fun x : ℝ => (standardBump x : ℂ)) = phi by rfl]
  by_cases hN : N = 0
  · subst N
    have hC : 0 ≤ C_standardBumpPropertiesTilde m 0 := by
      rw [C_standardBumpPropertiesTilde]
      positivity
    calc
      ‖iteratedDeriv m phi x‖ = ‖FourierTransformInv.fourierInv g x‖ := by
        rw [hderiv]
      _ ≤ (2 : ℝ) ^ (0 + 2) * C_standardBumpPropertiesTilde m 0 *
          bracketBump x ^ (0 : ℕ) :=
        aux_fourierProfile_decay_zero g (C_standardBumpPropertiesTilde m 0) hC hgSupp
          (by intro xi; exact hgProfile 0 zero_le xi) x
      _ = C_standardBumpProperties m 0 * bracketBump x ^ (0 : ℕ) := by
        rw [show (2 : ℝ) ^ (0 + 2) * C_standardBumpPropertiesTilde m 0 =
          C_standardBumpProperties m 0 by
          rw [C_standardBumpPropertiesTilde, C_standardBumpProperties, ← pow_add]
          congr 1
          omega]
  · have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hC : 0 ≤ C_standardBumpPropertiesTilde m N := by
      rw [C_standardBumpPropertiesTilde]
      positivity
    calc
      ‖iteratedDeriv m phi x‖ = ‖FourierTransformInv.fourierInv g x‖ := by
        rw [hderiv]
      _ ≤ (2 : ℝ) ^ (N + 2) * C_standardBumpPropertiesTilde m N *
          bracketBump x ^ N :=
        aux_fourierProfile_decay_pos N hNpos g (C_standardBumpPropertiesTilde m N) hC hgCont hgSupp
          hgProfile x
      _ = C_standardBumpProperties m N * bracketBump x ^ N := by
        rw [show (2 : ℝ) ^ (N + 2) * C_standardBumpPropertiesTilde m N =
          C_standardBumpProperties m N by
          rw [C_standardBumpPropertiesTilde, C_standardBumpProperties, ← pow_add]
          congr 1
          omega]
end Auto
