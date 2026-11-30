-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.finiteMeshUndiscountDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:35:18.532166+00:00
-- url     : https://prove2.me/submissions/71be108c-066a-4899-aafa-4024bfa820f9

import Theorems.hex_29.hex_6a.Thm_Kyprianou_Ch06_WorkerC1_finiteExponentialUndiscountBound
import Mathlib
open Set
open scoped NNReal BigOperators
set_option autoImplicit false
theorem solution
    (U V : Finset NNReal) (c d : Real) (b : NNReal) (e : Real)
    (he : 0 ≤ e) (hU : ∀ u ∈ U, u ≤ b) (hV : ∀ v ∈ V, v ≤ b)
    (h : ∀ t : NNReal,
      |c * ∑ u ∈ U.filter (fun u => u ≤ t), Real.exp (-(u : Real)) -
       d * ∑ v ∈ V.filter (fun v => v ≤ t), Real.exp (-(v : Real))| ≤ e) :
    |c * (U.card : Real) - d * (V.card : Real)| ≤ 2 * Real.exp (b : Real) * e := by
  classical
  let W := U ∪ V
  let a (u : NNReal) : Real :=
    (if u ∈ U then c * Real.exp (-(u : Real)) else 0) -
    (if u ∈ V then d * Real.exp (-(u : Real)) else 0)
  have hW (u : NNReal) (hu : u ∈ W) : u ≤ b := by
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hU u hu
    · exact hV u hu
  have hsum (S : Finset NNReal) (hS : S ⊆ W) (f : NNReal → Real) :
      ∑ u ∈ S, a u * f u =
      c * ∑ u ∈ S.filter (fun u => u ∈ U), Real.exp (-(u : Real)) * f u -
      d * ∑ u ∈ S.filter (fun u => u ∈ V), Real.exp (-(u : Real)) * f u := by
    simp only [a,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> ring
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> ring
  have hfu (t : NNReal) :
      (W.filter (fun u => u ≤ t)).filter (fun u => u ∈ U) = U.filter (fun u => u ≤ t) := by
    ext u
    simp only [Finset.mem_filter,W,Finset.mem_union]
    tauto
  have hfv (t : NNReal) :
      (W.filter (fun u => u ≤ t)).filter (fun u => u ∈ V) = V.filter (fun u => u ≤ t) := by
    ext u
    simp only [Finset.mem_filter,W,Finset.mem_union]
    tauto
  have hp (t : NNReal) : |∑ u ∈ W.filter (fun u => u ≤ t), a u| ≤ e := by
    have hh := hsum (W.filter (fun u => u ≤ t)) (Finset.filter_subset _ _) (fun _ => 1)
    simp only [mul_one,hfu,hfv] at hh
    rw [hh]
    exact h t
  have hab := Kyprianou.Ch06.WorkerC1.finiteExponentialUndiscountBound W a b e he hW hp
  have hh := hsum W (Finset.Subset.refl W) (fun u => Real.exp (u : Real))
  have hUeq : W.filter (fun u => u ∈ U) = U := by
    ext u
    simp only [Finset.mem_filter,W,Finset.mem_union]
    tauto
  have hVeq : W.filter (fun u => u ∈ V) = V := by
    ext u
    simp only [Finset.mem_filter,W,Finset.mem_union]
    tauto
  simp only [hUeq,hVeq,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  simp_rw [mul_comm (Real.exp _) (a _)] at hab
  rw [hh] at hab
  exact hab
