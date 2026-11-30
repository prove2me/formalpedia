-- Prove2me | solution 1 for D1Bound5.finiteN3_residual_norm_lt_point
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:51:50.362311+00:00
-- url     : https://prove2.me/submissions/990fe2ba-4c85-4e50-967b-a8e44854b0f0

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_34.hex_6e.Def_D1Bound5_BennettTwoIntegralEntries_Definitions
import Definitions.hex_52.hex_36.Def_D1Bound5_FiniteN3Matrix_Definitions
import Definitions.hex_85.hex_fa.Def_D1Bound5_FiniteN3Residual_Definitions
import Theorems.hex_ba.hex_70.Thm_D1Bound5_bennettTwoClearedEntry_residual_norm_le
import Theorems.hex_21.hex_f9.Thm_D1Bound5_finiteN3RowFactor_ne_zero
import Theorems.hex_d0.hex_b5.Thm_D1Bound5_finiteN3_beta
import Theorems.hex_09.hex_f4.Thm_D1Bound5_finiteN3_residual_identity
import Theorems.hex_9e.hex_38.Thm_D1Bound5_finite_eta_reciprocal_lt

section
open Polynomial

namespace D1Bound5









/-- Actual residual with the row factor retained. This sharper form also
supports fixed-anchor and anchor-ratio refinements. -/
theorem _root_.solution (x y c : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hxy : x ≠ y)
    (hXY : ‖x‖ ≤ ‖y‖) (hXC : 1000 ≤ ‖x‖*‖c‖) (i : Fin 3) :
    ‖finiteN3Residual x y c i‖ <
      (101/100 : ℝ)*(35/65536)*(4*‖x-y‖^2/(‖x‖*‖y‖*‖c‖^2))^3 /
        (4*‖finiteN3RowFactor x y i‖) := by
  have hbase : 0 < (4*‖x-y‖^2/(‖x‖*‖y‖*‖c‖^2))^3 := by
    have hX := norm_pos_iff.mpr hx
    have hY := norm_pos_iff.mpr hy
    have hC := norm_pos_iff.mpr hc
    have hD := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  have hrow : 0 < ‖finiteN3RowFactor x y i‖ :=
    norm_pos_iff.mpr (finiteN3RowFactor_ne_zero x y hx hy hxy i)
  have hres := bennettTwoClearedEntry_residual_norm_le x y c hx hy hc hxy
    hXY (by linarith) 3 (by decide) i
  norm_num only [Nat.cast_ofNat] at hres
  rw [finiteN3_beta] at hres
  have heta := finite_eta_reciprocal_lt (‖x‖*‖c‖) (11/2 : ℝ) hXC (by norm_num)
  have hbound :
      ‖∑ j, bennettTwoClearedEntry x y c 3 i j *
          (1+bennettTwoNodes x y j*(x*y*c)⁻¹)^(1/2 : ℂ)‖ <
        (101/100 : ℝ)*(35/65536)*(4*‖x-y‖^2/(‖x‖*‖y‖*‖c‖^2))^3 := by
    apply hres.trans_lt
    have hm := mul_lt_mul_of_pos_left heta
      (mul_pos hbase (by norm_num : (0 : ℝ) < 35/65536))
    convert hm using 1 <;> ring
  rw [← finiteN3_residual_identity x y c hx hy hxy i,
    norm_mul,norm_mul] at hbound
  norm_num only [Complex.norm_ofNat] at hbound
  exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hbound])





end D1Bound5
end
