-- Prove2me | solution 1 for Auto.aux_fourier_setIntegral_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:48:16.161945+00:00
-- url     : https://prove2.me/submissions/0c3c11a9-1ce4-4c6e-bef4-7e2098a4d0ba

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
theorem _root_.solution
    {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (k : ℝ → V → ℂ) (a b : ℝ) (xi : V)
    (h : Integrable (fun q : ℝ × V =>
      Complex.exp (↑(-2 * Real.pi * ⟪q.2, xi⟫) * Complex.I) • k q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod volume)) :
    FourierTransform.fourier (fun u : V => ∫ t in Set.Icc a b, k t u) xi =
      ∫ t in Set.Icc a b, FourierTransform.fourier (k t) xi := by
  simp_rw [Real.fourier_eq']
  simp_rw [← integral_smul]
  rw [← integral_integral_swap h]
end Auto
