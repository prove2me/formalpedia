-- Prove2me | solution 1 for Auto.aux_fourier_conj_of_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:06:20.014843+00:00
-- url     : https://prove2.me/submissions/e84b67c2-4751-4355-95f3-f5eb1a533c43

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun u => (Psi u : ℂ)) (-w) =
      (starRingEnd ℂ) (FourierTransform.fourier (fun u => (Psi u : ℂ)) w) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  change (∫ v : EuclideanSpace ℝ (Fin 2),
      𝐞 (-inner ℝ v (-w)) • (Psi v : ℂ)) =
    ∫ v : EuclideanSpace ℝ (Fin 2),
      star (𝐞 (-inner ℝ v w) • (Psi v : ℂ))
  apply integral_congr_ae
  filter_upwards [] with u
  rw [Circle.smul_def, Circle.smul_def, Real.fourierChar_apply,
    Real.fourierChar_apply]
  change Complex.exp (↑(2 * Real.pi * (-inner ℝ u (-w))) * Complex.I) * (Psi u : ℂ) =
    (starRingEnd ℂ)
      (Complex.exp (↑(2 * Real.pi * (-inner ℝ u w)) * Complex.I) * (Psi u : ℂ))
  rw [map_mul]
  congr 1
  · rw [← Complex.exp_conj]
    rw [inner_neg_right]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  · simp
end Auto
