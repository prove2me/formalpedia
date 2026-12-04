-- Prove2me | solution 1 for finiteChronologicalRangeEstimatorMeshIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:28:27.359291+00:00
-- url     : https://prove2.me/submissions/698210e6-0f3f-4eb4-b8cd-8fd719df4d50

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology Interval BigOperators
set_option autoImplicit false

theorem solution
    (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) (q : ℝ) :
    let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
    (∫ x in p 0..p n, q * Real.exp (-q * (x - g x))) =
      ∑ i ∈ Finset.range n, (1 - Real.exp (-q * (p (i+1) - p i))) := by
  dsimp only
  let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
  let f (x : ℝ) := q * Real.exp (-q * (x - g x))
  change (∫ x in p 0..p n, f x) = _
  have hcell (i : ℕ) (hi : i < n) :
      EqOn f (fun x => q * Real.exp (-q * (x - p i))) (Ι (p i) (p (i+1))) := by
    intro x hx
    rw [uIoc_of_le (hp (Nat.le_succ i))] at hx
    have hg : g x = p i := by
      apply le_antisymm
      · apply csSup_le
        · exact ⟨p i,⟨i,hi.le,rfl⟩,hx.1⟩
        · intro z hz
          obtain ⟨⟨j,_,rfl⟩,hj⟩ := hz
          have hji : j ≤ i := by
            by_contra! hc
            exact (not_lt_of_ge (hx.2.trans (hp hc))) hj
          exact hp hji
      · apply le_csSup ⟨x,fun _ h => h.2.le⟩
        exact ⟨⟨i,hi.le,rfl⟩,hx.1⟩
    simp [f,hg]
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i+1)) := by
    have hC : Continuous (fun x => q * Real.exp (-q * (x - p i))) := by fun_prop
    exact (hC.intervalIntegrable _ _).congr (hcell i hi).symm
  rw [← intervalIntegral.sum_integral_adjacent_intervals hInt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall (hcell i (Finset.mem_range.mp hi)))]
  have hD (x : ℝ) : HasDerivAt (fun u => -Real.exp (-q * (u - p i)))
      (q * Real.exp (-q * (x-p i))) x := by
    have hh : HasDerivAt (fun u : ℝ => -q * (u - p i)) (-q) x := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id x).sub_const (p i)).const_mul (-q))
    convert hh.exp.neg using 1 <;> try rfl
    ring
  calc
    _ = -(Real.exp (-q * (p (i+1)-p i))) - (-(Real.exp (-q * (p i-p i)))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p i) (b := p (i+1))
        (f := fun u : ℝ => -Real.exp (-q * (u-p i)))
        (fun x _ => hD x)
        ((show Continuous (fun x => q * Real.exp (-q * (x-p i))) from by fun_prop).intervalIntegrable _ _)
    _ = _ := by simp [sub_eq_add_neg,add_comm]
