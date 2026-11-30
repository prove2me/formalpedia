-- Prove2me | solution 1 for Auto.aux_caseOne_m1_orientation_one_rho_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:24.123227+00:00
-- url     : https://prove2.me/submissions/fd1b77bf-09e0-4727-bba8-bde2683ec1d1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_2f.hex_62.Thm_Auto_aux_nMultiplierRho_positive_difference_bound
public import Theorems.hex_e6.hex_69.Thm_Auto_aux_caseOne_m1_move_twoPi_out
public import Theorems.hex_70.hex_72.Thm_Auto_aux_caseOne_m1_sqrt_loss_bump
public import Theorems.hex_7b.hex_47.Thm_Auto_aux_caseOne_m1_integral_le_of_pointwise
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1)
    (q : SequencePair × Fin 2) (hq₀ : SpacedSequence (q.1 0))
    (hq₁ : SpacedSequence (q.1 1)) (hqu : q.2 = 1) (lambda r : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
    (hr : 0 ≤ r)
    (hminloss : ∀ p : ℝ, min 1 (lambda⁻¹ * |p|) ≤
      r * Real.sqrt (1 + (q.1 0 j)⁻¹ * |p|))
    (ht₀lambda : q.1 0 j ≤ lambda) (w₀ w₁ : ℝ) :
    (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤
      (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) * r *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lambda) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) := by
  let A : ℝ := C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2
  let t₀ : ℝ := q.1 0 j
  let t₁ : ℝ := q.1 1 j
  let K : ℝ := 2 * Real.pi * A * r
  have hlambda_pos : 0 < lambda := by
    rw [hlambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have ht₀ : 0 < t₀ := by simpa [t₀] using (hq₀ j).1
  have ht₁ : 0 < t₁ := by simpa [t₁] using (hq₁ j).1
  have hA : 0 ≤ A := by
    have hK : 0 ≤ C_meanValueBumpEstimate 2 := by
      unfold C_meanValueBumpEstimate
      positivity
    have hM : 0 ≤ aux_maxUpTo C_gaussianBumpEstimate 2 :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans
        (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
    have hT : 0 ≤ aux_maxUpTo
        (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) 2 := by
      have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
        simpa using aux_C_secondGaussianEstimate_nonneg 0
      exact hzero.trans
        (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l)
          (Nat.zero_le _))
    have hmean : 0 ≤ C_meanFourScaleGaussianKernel 2 := by
      unfold C_meanFourScaleGaussianKernel
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hK) hM)
        (mul_nonneg (mul_nonneg (by norm_num) hK) hT)
    dsimp [A]
    rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hqterm (p : ℝ) : aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) =
      scaledBracketBump 2 t₀ (-Real.sqrt 2 * p) *
        scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁) := by
    have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hsquare : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
    have hfirst : (W q.2 (-w₁ - p, w₁ - p)).1 = -Real.sqrt 2 * p := by
      rw [hqu]
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      calc
        (-w₁ - p) + (w₁ - p) = -2 * p := by ring
        _ = -(Real.sqrt 2)^2 * p := by rw [hsquare]
        _ = (-Real.sqrt 2 * p) * Real.sqrt 2 := by ring
    have hsecond : (W q.2 (-w₁ - p, w₁ - p)).2 = Real.sqrt 2 * w₁ := by
      rw [hqu]
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      calc
        -(-w₁ - p) + (w₁ - p) = 2 * w₁ := by ring
        _ = (Real.sqrt 2)^2 * w₁ := by rw [hsquare]
        _ = (Real.sqrt 2 * w₁) * Real.sqrt 2 := by ring
    simp [aux_kernelBracketProduct, t₀, t₁, hfirst, hsecond]
  let f : ℝ → ℝ := fun p =>
    |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
      aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    rw [hqterm]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg
      (aux_scaledBracketBump_nonneg 2 ht₀ _) (aux_scaledBracketBump_nonneg 2 ht₁ _))
  have hpoint (p : ℝ) : f p ≤ K *
      ((scaledBracketBumpReal 2 lambda w₀ + scaledBracketBumpReal 2 lambda (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) := by
    have hrho := aux_nMultiplierRho_positive_difference_bound γ hkn ι i j hzero hpositive w₀ p
    rw [← hlambda] at hrho
    have hqnon : 0 ≤ aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) := by
      rw [hqterm]
      exact mul_nonneg (aux_scaledBracketBump_nonneg 2 ht₀ _)
        (aux_scaledBracketBump_nonneg 2 ht₁ _)
    have hmul := mul_le_mul_of_nonneg_right hrho hqnon
    have hB : 0 ≤
        (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
          aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) := by
      apply mul_nonneg
      · apply add_nonneg <;> apply aux_scaledBracketBump_nonneg <;> exact hlambda_pos
      · exact hqnon
    have hpi := aux_caseOne_m1_move_twoPi_out (A := A) (lambda := lambda) (y := p)
      (B := (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) hA hlambda_pos hB
    have hmin := hminloss p
    have hpiA : 0 ≤ 2 * Real.pi * A := by positivity
    have hafterMin :
        (2 * Real.pi * A) * min 1 (lambda⁻¹ * |p|) *
          ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
            aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤
          (2 * Real.pi * A) * (r * Real.sqrt (1 + t₀⁻¹ * |p|)) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hpiA) hB
    have hsumNonneg : 0 ≤ scaledBracketBump 2 lambda (w₀ + p) +
        scaledBracketBump 2 lambda w₀ :=
      add_nonneg (aux_scaledBracketBump_nonneg 2 hlambda_pos _)
        (aux_scaledBracketBump_nonneg 2 hlambda_pos _)
    have hlast : Real.sqrt (1 + t₀⁻¹ * |p|) *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) ≤
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁) := by
      rw [hqterm]
      calc
        Real.sqrt (1 + t₀⁻¹ * |p|) *
            (scaledBracketBump 2 t₀ (-Real.sqrt 2 * p) *
              scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁)) =
            (Real.sqrt (1 + t₀⁻¹ * |p|) *
              scaledBracketBump 2 t₀ (-Real.sqrt 2 * p)) *
              scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁) := by ring
        _ ≤ scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
              scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁) :=
          mul_le_mul_of_nonneg_right (aux_caseOne_m1_sqrt_loss_bump t₀ p ht₀)
            (aux_scaledBracketBump_nonneg 2 ht₁ _)
    have hconvert :
        (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
            (scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
              scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁)) =
          (scaledBracketBumpReal 2 lambda w₀ + scaledBracketBumpReal 2 lambda (w₀ + p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
              scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁) := by
      rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
        ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq,
        ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      ring
    dsimp [f, K]
    have hmul' :
        |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
            aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) ≤
          (C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
            min 1 (2 * Real.pi * lambda⁻¹ * |p|)) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by
      calc
        _ ≤ C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
            min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
              (scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
                aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) := hmul
        _ = _ := by ring
    calc
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
          aux_kernelBracketProduct q j (-w₁ - p, w₁ - p) ≤
          A * min 1 (2 * Real.pi * lambda⁻¹ * |p|) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by
            dsimp [A]
            exact hmul'
      _ ≤ (2 * Real.pi * A) * min 1 (lambda⁻¹ * |p|) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := hpi
      _ ≤ (2 * Real.pi * A) * (r * Real.sqrt (1 + t₀⁻¹ * |p|)) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := hafterMin
      _ = (2 * Real.pi * A * r) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              (Real.sqrt (1 + t₀⁻¹ * |p|) *
                aux_kernelBracketProduct q j (-w₁ - p, w₁ - p))) := by ring
      _ ≤ (2 * Real.pi * A * r) *
            ((scaledBracketBump 2 lambda (w₀ + p) + scaledBracketBump 2 lambda w₀) *
              (scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
                scaledBracketBump 2 t₁ (Real.sqrt 2 * w₁))) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left hlast hsumNonneg
            · positivity
      _ = (2 * Real.pi * A * r) *
            ((scaledBracketBumpReal 2 lambda w₀ + scaledBracketBumpReal 2 lambda (w₀ + p)) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
                scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) := by rw [hconvert]
  have hmain := aux_caseOne_m1_integral_le_of_pointwise w₀ w₁ lambda t₀ t₁ K
    hlambda_pos ht₀ ht₁ (by simpa [t₀] using ht₀lambda) hK f hfnon hpoint
  change (∫ p : ℝ, f p) ≤ _
  calc
    (∫ p : ℝ, f p) ≤ K *
        (2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
          scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lambda) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁)) := hmain
    _ = (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) * r *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lambda) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) := by
      dsimp [K, A, t₁]
      ring
end Auto
