-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:33:51.030555+00:00
-- url     : https://prove2.me/submissions/765db03c-385b-4ce0-80a4-32c5f007e35b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_1f.hex_fe.Thm_Auto_aux_secondGaussianMultiplier_iteratedDeriv_integrable
public import Theorems.hex_6b.hex_4d.Thm_Auto_aux_secondGaussian_l1_tail_bound
public import Theorems.hex_86.hex_db.Thm_Auto_aux_secondGaussianMultiplier_tail_bound
public import Theorems.hex_86.hex_d7.Thm_Auto_aux_secondGaussian_constant_normalization

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      (∫ xi : ℝ, ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      c * C_secondGaussianEstimate N := by
  let A : ℝ := 2 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
    (2 * Real.pi) ^ l * C_gaussianBumpEstimate l * C_faaDiBruno (N - l)
  have hInt : Integrable (iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu)) :=
    aux_secondGaussianMultiplier_iteratedDeriv_integrable N phiHat mu lambda t nu hmu hmulambda
      hlambda ht hplateau hphi hsupp
  have hraw : (∫ xi : ℝ, ‖iteratedDeriv N
      (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤ 4 * A := by
    exact aux_secondGaussian_l1_tail_bound A hInt (by
      intro xi
      simpa only [A] using aux_secondGaussianMultiplier_tail_bound N c phiHat mu lambda t nu
        hc hmu hmulambda hlambda ht hnu hplateau hphi hsupp hphiBound xi)
  have hraw' : (∫ xi : ℝ, ‖iteratedDeriv N
      (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l) := by
    calc
      (∫ xi : ℝ, ‖iteratedDeriv N
          (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤ 4 * A := hraw
      _ = 8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l) := by
        dsimp [A]
        ring
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        (∫ xi : ℝ, ‖iteratedDeriv N
          (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        (8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) :=
      mul_le_mul_of_nonneg_left hraw' (by positivity)
    _ = c * C_secondGaussianEstimate N := aux_secondGaussian_constant_normalization N c
end Auto
