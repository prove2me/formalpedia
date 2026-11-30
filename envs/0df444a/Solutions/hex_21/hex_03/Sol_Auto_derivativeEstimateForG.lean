-- Prove2me | solution 1 for Auto.derivativeEstimateForG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:46:35.230129+00:00
-- url     : https://prove2.me/submissions/3bbb35b8-f418-4cec-8306-0133c5df662c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_e2.hex_6a.Thm_Auto_aux_derivativeEstimateForG_descPochhammer_bound
public import Theorems.hex_d2.hex_0a.Thm_Auto_aux_derivativeEstimateForG_rpow_bound
public import Theorems.hex_97.hex_cf.Thm_Auto_aux_derivativeEstimateForG_iteratedDeriv_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {nu x : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16))) :
    |iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu - 1) x| ≤
      C_derivativeEstimateForG N := by
  let a : ℝ := 1 - Real.exp (-3 * Real.pi / 16)
  have hexp : Real.exp (-3 * Real.pi / 16) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    have : 0 < Real.pi := Real.pi_pos
    linarith
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have : 0 < Real.exp (-3 * Real.pi / 16) := Real.exp_pos _
    linarith
  have hbase : a ≤ 1 - x := by
    dsimp [a]
    linarith [hx.2]
  have hbase0 : 0 < 1 - x := ha0.trans_le hbase
  have hbase1 : 1 - x ≤ 1 := by linarith [hx.1]
  by_cases hN : N = 0
  · subst N
    have hpower : 1 ≤ (1 - x) ^ nu :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hbase0 hbase1 hnu.2.le
    have hcomp : (1 - x) ^ nu ≤ (1 - x) ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1
      linarith [hnu.1]
    have hscale : (1 - x) ^ (-1 : ℝ) ≤ a ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha0 hbase (by norm_num)
    rw [iteratedDeriv_zero, abs_of_nonneg (sub_nonneg.mpr hpower)]
    calc
      (1 - x) ^ nu - 1 ≤ (1 - x) ^ nu := sub_le_self _ zero_le_one
      _ ≤ (1 - x) ^ (-1 : ℝ) := hcomp
      _ ≤ a ^ (-1 : ℝ) := hscale
      _ = C_derivativeEstimateForG 0 := by
        simp [C_derivativeEstimateForG, a]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hformula := aux_derivativeEstimateForG_iteratedDeriv_pos N hNpos nu x
    rw [hformula, abs_mul, abs_mul]
    have hsign : |(-1 : ℝ) ^ N| = 1 := by
      rw [abs_pow]
      norm_num
    have hpowerpos : 0 < (1 - x) ^ (nu - (N : ℝ)) :=
      Real.rpow_pos_of_pos hbase0 _
    rw [hsign, abs_of_pos hpowerpos, one_mul]
    have hcoeff : |(descPochhammer ℝ N).eval nu| ≤ (N.factorial : ℝ) :=
      aux_derivativeEstimateForG_descPochhammer_bound N hnu.1 hnu.2.le
    have hpowbound : (1 - x) ^ (nu - (N : ℝ)) ≤
        a ^ (-((N + 1 : ℕ) : ℝ)) := by
      exact aux_derivativeEstimateForG_rpow_bound hnu.1 hnu.2.le hx.2
    calc
      |(descPochhammer ℝ N).eval nu| * (1 - x) ^ (nu - (N : ℝ)) ≤
          (N.factorial : ℝ) * a ^ (-((N + 1 : ℕ) : ℝ)) := by
        exact mul_le_mul hcoeff hpowbound (Real.rpow_nonneg hbase0.le _) (by positivity)
      _ = C_derivativeEstimateForG N := by
        simp [C_derivativeEstimateForG, a]
end Auto
