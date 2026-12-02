-- Prove2me | solution 1 for UnitaryProducts.Corrector.positiveFrameSeries_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:09:12.402358+00:00
-- url     : https://prove2.me/submissions/62db008d-e227-467c-b250-f1b4d0e2018d

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Theorems.hex_b4.hex_5d.Thm_UnitaryProducts_Corrector_frameCoeff_odd


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (x : ℝ) :
    positiveFrameSeries (x : ℂ) = (frameBound |x| : ℂ) := by
  rw [positiveFrameSeries, frameBound, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(even_two_mul k).pow_abs]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  · simp only [frameCoeff_odd, Complex.ofReal_zero, zero_smul, zero_mul]
end UnitaryProducts.Corrector
