-- Prove2me | solution 1 for NestedLogitAssort.PartialCapture.xhat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:42:34.737303+00:00
-- url     : https://prove2.me/submissions/d1560aa9-7330-4f7e-8d00-47fde556b4ec

import Definitions.hex_30.hex_5a.Def_NestedLogitAssort_PartialCapture_IsOpt4
import Definitions.hex_37.hex_70.Def_NestedLogitAssort_PartialCapture_Cand
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
open NestedLogitAssort.PartialCapture in
theorem solution {M : Type*} [Fintype M] {n : ℕ}
    (I : Instance M n)
    (hv0 : 0 ≤ I.v0) (hw0 : ∀ i, 0 ≤ I.w0 i) (hv : ∀ i j, 0 ≤ I.v i j)
    (hr : ∀ i j, 0 ≤ I.r i j) (hanti : ∀ i, Antitone (I.r i))
    (hγ0 : ∀ i, 0 ≤ I.γ i) (hγ1 : ∀ i, I.γ i ≤ 1)
    (x : ℝ) (y : M → ℝ) (hopt : IsOpt4 I (Cand I) x y) :
    0 ≤ x := by
  have hfeas : Feas4 I (Cand I) (2 * x) (fun i => 2 * y i) := by
    constructor
    · calc
        (∑ i, 2 * y i) = 2 * ∑ i, y i := (Finset.mul_sum ..).symm
        _ ≤ 2 * (I.v0 * x) := mul_le_mul_of_nonneg_left hopt.1.1 (by norm_num)
        _ = I.v0 * (2 * x) := by ring
    · intro i S hS
      have hV : 0 ≤ V I i S := add_nonneg (hw0 i) (Finset.sum_nonneg (fun j _ => hv i j))
      have hR : 0 ≤ R I i S := div_nonneg
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hr i j) (hv i j))) hV
      have hpow : 0 ≤ (V I i S) ^ (I.γ i) := Real.rpow_nonneg hV _
      have h := hopt.1.2 i S hS
      change (V I i S) ^ (I.γ i) * (R I i S - x) ≤ y i at h
      change (V I i S) ^ (I.γ i) * (R I i S - 2 * x) ≤ 2 * y i
      nlinarith [mul_nonneg hpow hR]
  have h := hopt.2 (2 * x) (fun i => 2 * y i) hfeas
  linarith
