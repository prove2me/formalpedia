-- Prove2me | solution 1 for D1Bound5.finiteN2_fixed_height
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:48:25.562395+00:00
-- url     : https://prove2.me/submissions/dbdf749c-58e9-473e-b13c-64deb762af4d

import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_98.hex_62.Def_D1Bound5_FiniteHomogeneousTwo_Definitions
import Definitions.hex_63.hex_65.Def_D1Bound5_FiniteN2Height_Definitions
import Definitions.hex_60.hex_6a.Def_D1Bound5_FiniteN2Matrix_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_a9.hex_6e.Def_D1Bound5_OneSmallN2FixedArithmetic_Definitions
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions
import Theorems.hex_4c.hex_83.Thm_D1Bound5_QuadInt_norm_nonneg
import Theorems.hex_58.hex_e4.Thm_D1Bound5_finiteN2FixedPolynomial_norm_sq
import Theorems.hex_57.hex_b3.Thm_D1Bound5_finiteN2FixedPolynomial_scaled_le
import Theorems.hex_cd.hex_d5.Thm_D1Bound5_finiteN2_root_coeff_decomposition
import Theorems.hex_02.hex_d5.Thm_D1Bound5_finite_norm_quadratic_le
import Theorems.hex_9e.hex_2c.Thm_D1Bound5_norm_sq_full_ring_equiv
import Theorems.hex_17.hex_ad.Thm_D1Bound5_oneSmallCutoffRows_finiteN2FixedBound
import Theorems.hex_db.hex_dd.Thm_D1Bound5_smallExtensionSymmetry_norm

section
open Finset
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt















/-- The kernel-checked fixed-pair coefficients give the actual strict
N2 height with the printed M2, with cancellation preserved separately
at every degree of the terminal parameter. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (phi : K →+* ℂ) (r : OneSmallCutoffRow) (hr : r ∈ oneSmallCutoffRows)
    (e : QuadInt r.triple.tau r.triple.nu ≃+* 𝓞 K)
    (sgn conj : Bool) (x y c : 𝓞 K)
    (hx : smallExtensionSymmetry sgn conj (e.symm x) = r.triple.anchorA)
    (hy : smallExtensionSymmetry sgn conj (e.symm y) = r.triple.anchorB)
    (hy0 : phi (y : K) ≠ 0) (hC : 1000 ≤ ‖phi (c : K)‖)
    (hCB : 200*‖phi (y : K)‖ ≤ ‖phi (c : K)‖) (i : Fin 3) :
    (101/100 : ℝ)*(‖finiteN2Left (phi (x : K)) (phi (y : K)) (phi (c : K)) i‖+
      ‖finiteN2Right (phi (x : K)) (phi (y : K)) (phi (c : K)) i‖) <
      (r.M2 : ℝ)*‖phi (y : K)‖^4*‖phi (c : K)‖^2 := by
  let X := phi (x : K)
  let Y := phi (y : K)
  let Z := phi (c : K)
  let B := ‖Y‖
  let C := ‖Z‖
  have hB : 0 < B := norm_pos_iff.mpr hy0
  have hC0 : 0 < C := by change 0 < ‖phi (c : K)‖; linarith only [hC]
  have hBsq : B^2 = (r.b0 : ℝ) := by
    have hn : B^2 = ((smallExtensionSymmetry sgn conj (e.symm y)).norm : ℝ) := by
      simpa only [smallExtensionSymmetry_norm,RingEquiv.apply_symm_apply] using
        norm_sq_full_ring_equiv e phi (e.symm y)
    rw [hy] at hn
    simpa [OneSmallCutoffRow.b0] using hn
  obtain ⟨w,hw,hsq,hrow⟩ := oneSmallCutoffRows_finiteN2FixedBound r hr
  have hcoef (j : Fin 2) (ell : Fin 3) :
      ‖finiteN2FixedPolynomial X Y i j ell‖*C^(ell : ℕ) ≤
        (w i j ell : ℝ)*B^4*C^2 := by
    have hn := finiteN2FixedPolynomial_norm_sq phi e sgn conj x y i j ell
    rw [hx,hy] at hn
    have hb : ‖finiteN2FixedPolynomial X Y i j ell‖^2 ≤
        if B^2 ≤ 25 then (w i j ell : ℝ)^2*(B^2)^4*1000^(4-2*(ell : ℕ))
        else (w i j ell : ℝ)^2*(B^2)^(6-(ell : ℕ))*200^(4-2*(ell : ℕ)) := by
      rw [hBsq,hn]
      split_ifs with hcase
      · have hc : r.b0 ≤ 25 := by exact_mod_cast hcase
        have h := hsq i j ell
        rw [if_pos hc] at h
        exact_mod_cast h
      · have hc : ¬ r.b0 ≤ 25 := by exact_mod_cast hcase
        have h := hsq i j ell
        rw [if_neg hc] at h
        exact_mod_cast h
    exact finiteN2FixedPolynomial_scaled_le B C (w i j ell : ℝ)
      ‖finiteN2FixedPolynomial X Y i j ell‖ ell hB hC hCB
      (by exact_mod_cast hw i j ell) (norm_nonneg _) hb
  have hcolumn (j : Fin 2) :
      ‖![finiteN2Left X Y Z i,finiteN2Right X Y Z i] j‖ ≤
        ((w i j 0 : ℝ)+(w i j 1 : ℝ)+(w i j 2 : ℝ))*B^4*C^2 := by
    rw [finiteN2_root_coeff_decomposition]
    have hh := finite_norm_quadratic_le
      (finiteHomogeneousTwo 2 (finiteN2Coeff0 i j) X Y)
      (finiteHomogeneousTwo 3 (finiteN2Coeff1 i j) X Y)
      (finiteHomogeneousTwo 4 (finiteN2Coeff2 i j) X Y) Z
    have h0 := hcoef j 0
    have h1 := hcoef j 1
    have h2 := hcoef j 2
    norm_num [finiteN2FixedPolynomial] at h0 h1 h2
    change ‖finiteHomogeneousTwo 4 (finiteN2Coeff2 i j) X Y‖*C^2 ≤
      (w i j 2 : ℝ)*B^4*C^2 at h2
    change ‖finiteHomogeneousTwo 2 (finiteN2Coeff0 i j) X Y+
      finiteHomogeneousTwo 3 (finiteN2Coeff1 i j) X Y*Z+
      finiteHomogeneousTwo 4 (finiteN2Coeff2 i j) X Y*Z^2‖ ≤
      ‖finiteHomogeneousTwo 2 (finiteN2Coeff0 i j) X Y‖+
      ‖finiteHomogeneousTwo 3 (finiteN2Coeff1 i j) X Y‖*C+
      ‖finiteHomogeneousTwo 4 (finiteN2Coeff2 i j) X Y‖*C^2 at hh
    nlinarith only [hh,h0,h1,h2]
  have hsum := add_le_add (hcolumn 0) (hcolumn 1)
  change ‖finiteN2Left X Y Z i‖+‖finiteN2Right X Y Z i‖ ≤ _ at hsum
  have hheight : (101/100 : ℝ)*
      ((w i 0 0 : ℝ)+(w i 0 1 : ℝ)+(w i 0 2 : ℝ)+
        ((w i 1 0 : ℝ)+(w i 1 1 : ℝ)+(w i 1 2 : ℝ))) < (r.M2 : ℝ) := by
    have hh : (101/100 : ℝ)*(∑ j, ∑ ell, (w i j ell : ℝ)) < (r.M2 : ℝ) := by
      have hhq := (Rat.cast_lt (K := ℝ)).2 (hrow i)
      push_cast at hhq
      exact hhq
    simpa [Fin.sum_univ_succ,add_assoc] using hh
  have hfirst := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 101/100)
  have hlast := mul_lt_mul_of_pos_right hheight (by positivity : 0 < B^4*C^2)
  nlinarith only [hfirst,hlast]

end D1Bound5
end
