-- Prove2me | solution 1 for D1Bound5.full_ring_finiteN3Ab_fixed_interval_excluded
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:21:25.426593+00:00
-- url     : https://prove2.me/submissions/d8811a80-2ecf-4ad7-9733-fcad73e4953e

import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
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
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Convert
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
import Definitions.hex_8a.hex_db.Def_D1Bound5_FiniteN3FixedHeight_Definitions
import Definitions.hex_52.hex_36.Def_D1Bound5_FiniteN3Matrix_Definitions
import Definitions.hex_c4.hex_5f.Def_D1Bound5_IsD1
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions
import Theorems.hex_00.hex_6c.Thm_D1Bound5_finiteN3_fixed_height
import Theorems.hex_7b.hex_3a.Thm_D1Bound5_full_ring_finiteN3_fixed_interval_of_bounds
import Theorems.hex_12.hex_a1.Thm_D1Bound5_oneSmallCutoffRows_finiteN3AbFixedBound
import Theorems.hex_b1.hex_ab.Thm_D1Bound5_oneSmallCutoffRows_valid
import Theorems.hex_e6.hex_8b.Thm_D1Bound5_oneSmall_fixed_pair_geometry
import Theorems.hex_d3.hex_c8.Thm_D1Bound5_one_le_norm_integer

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt

/-- The fixed-table N3Ab interval from actual evaluated root coefficients. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    {S : Finset (𝓞 K)} (hS : IsD1 S) (x y c d : 𝓞 K)
    (hxS : x ∈ S) (hyS : y ∈ S) (hcS : c ∈ S) (hdS : d ∈ S)
    (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c)
    (hxd : x ≠ d) (hyd : y ≠ d) (hcd : c ≠ d)
    (hXY : ‖phi (x : K)‖ ≤ ‖phi (y : K)‖)
    (hC1000 : 1000 ≤ ‖phi (c : K)‖)
    (hCY : 200*‖phi (y : K)‖ ≤ ‖phi (c : K)‖)
    (hCD : ‖phi (c : K)‖ ≤ ‖phi (d : K)‖)
    (r : OneSmallCutoffRow) (hr : r ∈ oneSmallCutoffRows)
    (e : QuadInt r.triple.tau r.triple.nu ≃+* 𝓞 K)
    (sgn conj : Bool)
    (hx : smallExtensionSymmetry sgn conj (e.symm x) = r.triple.anchorA)
    (hy : smallExtensionSymmetry sgn conj (e.symm y) = r.triple.anchorB)
    (hleft : 4*(r.Mn : ℝ)^2*‖phi (y : K)‖^14*‖phi (c : K)‖^7/
      (1-1/4000 : ℝ) ≤ ‖phi (d : K)‖)
    (hright : ‖phi (d : K)‖ ≤ ‖phi (c : K)‖^11/
      (4*(r.Rn : ℝ)^2*‖phi (y : K)‖^6*(1+1/4000 : ℝ))) : False := by
  let X := phi (x : K)
  let Y := phi (y : K)
  let A := ‖X‖
  let B := ‖Y‖
  let delta := ‖X-Y‖
  obtain ⟨hAsq,hBsq,hdsq,hdelta⟩ := oneSmall_fixed_pair_geometry phi r hr e sgn conj x y hx hy
  change A^2 = (r.a0 : ℝ) at hAsq
  change B^2 = (r.b0 : ℝ) at hBsq
  change delta^2 = (r.dab : ℝ) at hdsq
  change A < delta at hdelta
  have hA1 : 1 ≤ A := one_le_norm_integer hK phi (hS.1 x hxS)
  have hA : 0 < A := by linarith only [hA1]
  have hB : 0 < B := hA.trans_le hXY
  have hd : 0 < delta := hA.trans hdelta
  have hReq : (r.Rn : ℝ) = (3535/409600 : ℝ)*delta^6/B^6 := by
    simp only [OneSmallCutoffRow.Rn]
    push_cast
    rw [←hdsq,←hBsq]
    field_simp [hB.ne']
    <;> ring
  have hRpos : 0 < (r.Rn : ℝ) := by rw [hReq]; positivity
  have hR : (3535/409600 : ℝ)*delta^6 ≤ (r.Rn : ℝ)*B^6 := by
    rw [hReq]
    field_simp [hB.ne']
    <;> norm_num
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hM2,hMn,hM3,hM4,hM5,_⟩ :=
    oneSmallCutoffRows_valid r hr
  have hM : 0 < (r.Mn : ℝ) := by exact_mod_cast hMn
  obtain ⟨w,hw⟩ := oneSmallCutoffRows_finiteN3AbFixedBound r hr
  have hheight (i : Fin 3) := finiteN3_fixed_height phi r.triple.anchorA r.triple.anchorB
    r.Mn w hw e sgn conj x y c hx hy (norm_pos_iff.mp hB) hC1000 hCY i
  have hmax : max (delta^6) (A*delta^5) = delta^6 := by
    apply max_eq_left
    have hh := mul_le_mul_of_nonneg_right hdelta.le (pow_nonneg hd.le 5)
    nlinarith only [hh]
  have hdist : (3535/409600 : ℝ)*max (delta^6) (A*delta^5) ≤ (r.Rn : ℝ)*B^6 := by
    rw [hmax]
    exact hR
  exact full_ring_finiteN3_fixed_interval_of_bounds hK phi hS x y c d
    hxS hyS hcS hdS hxy hxc hyc hxd hyd hcd hXY hC1000 hCY hCD
    (r.Mn : ℝ) (r.Rn : ℝ) hM hRpos hheight hdist hleft hright

end D1Bound5
end
