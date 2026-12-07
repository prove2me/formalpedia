-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.negative_between_zero_and_positive_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:04:29.677285+00:00
-- url     : https://prove2.me/submissions/38133e21-0468-4caa-827c-9222480a157e

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) (r : Time) (hr : 0 < r)
    (hz : Mechanism.psi T r = 0) : Mechanism.psi T (r / 2) < 0 := by
  let a : Time := r / 2
  have haR : (a : ℝ) = (r : ℝ) / 2 := by simp [a]
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  let J := Mechanism.jumpIntegrand
  let g := fun z : Time => J r z / 2 - J a z
  have hInt := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).1
  have hgr : ∀ z : Time, g z = (Real.exp (-(r : ℝ) * (z : ℝ) / 2) - 1)^2 / 2 := by
    intro z
    have hExp : Real.exp (-(r : ℝ) * (z : ℝ)) =
        Real.exp (-(r : ℝ) * (z : ℝ) / 2)^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hExp' : -(a : ℝ) * (z : ℝ) = -(r : ℝ) * (z : ℝ) / 2 := by rw [haR]; ring
    dsimp [g,J,Mechanism.jumpIntegrand]
    rw [hExp,hExp',haR]
    by_cases h : z < 1 <;> simp only [h,if_true,if_false] <;> ring
  have hgn : ∀ z, 0 ≤ g z := fun z => by rw [hgr]; positivity
  have hgp (z : Time) (hz : z ≠ 0) : 0 < g z := by
    have hz' : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
    have hExp : Real.exp (-(r : ℝ) * (z : ℝ) / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    rw [hgr]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hExp.ne)) (by norm_num)
  have hgi : Integrable g T.jumps := ((hInt r).div_const 2).sub (hInt a)
  have hgiN := integral_nonneg (f := g) hgn (μ := T.jumps)
  have hgiP (h : T.jumps ≠ 0) : 0 < ∫ z, g z ∂T.jumps := by
    apply (integral_pos_iff_support_of_nonneg hgn hgi).mpr
    have hSubset : {0}ᶜ ⊆ Function.support g := by
      intro z hz
      exact (hgp z hz).ne'
    have hPos : 0 < T.jumps ({0}ᶜ) := by
      rw [measure_compl (measurableSet_singleton 0) (by rw [T.no_zero_atom]; exact ENNReal.zero_ne_top),
        T.no_zero_atom, tsub_zero]
      exact pos_iff_ne_zero.mpr (fun H => h (Measure.measure_univ_eq_zero.mp H))
    exact hPos.trans_le (measure_mono hSubset)
  have hEq : Mechanism.psi T r / 2 - Mechanism.psi T a =
      (T.gaussianVariance : ℝ) * (r : ℝ)^2 / 8 + ∫ z, g z ∂T.jumps := by
    rw [show (∫ z, g z ∂T.jumps) = (∫ z, J r z ∂T.jumps) / 2 - ∫ z, J a z ∂T.jumps from by
      unfold g
      rw [integral_sub ((hInt r).div_const 2) (hInt a), integral_div]]
    simp only [Mechanism.psi,hk,NNReal.coe_zero,neg_zero,zero_sub,haR,J]
    ring
  have hnp : 0 < (T.gaussianVariance : ℝ) * (r : ℝ)^2 / 8 + ∫ z, g z ∂T.jumps := by
    by_cases hQ : T.gaussianVariance = 0
    · by_cases hJ : T.jumps = 0
      · have hdr : T.drift = 0 := by
          have hf := hz
          simp [Mechanism.psi,hk,hQ,hJ,hr.ne'] at hf
          exact hf
        have hbad := hg.eventually_gt_atTop 1
        obtain ⟨b,hb⟩ := eventually_atTop.mp hbad
        have H := hb b le_rfl
        norm_num [Mechanism.psi,hk,hQ,hJ,hdr] at H
      · simp [hQ,hgiP hJ]
    · have hq : 0 < (T.gaussianVariance : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hQ)
      exact add_pos_of_pos_of_nonneg (by positivity) hgiN
  rw [hz,zero_div,zero_sub] at hEq
  linarith
