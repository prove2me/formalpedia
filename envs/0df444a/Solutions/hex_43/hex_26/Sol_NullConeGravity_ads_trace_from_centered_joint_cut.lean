-- Prove2me | solution 1 for NullConeGravity.ads_trace_from_centered_joint_cut
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:11:39.654568+00:00
-- url     : https://prove2.me/submissions/61756cc9-d193-47a5-895c-8f22ca5a0694

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Filter
open scoped BigOperators Topology

theorem solution {ι Area : Type*} [Fintype Area] [DecidableEq Area]
    (w : ι → ℝ) (v : Area → ℝ) (band : Finset Area)
    (nonnegative : ∀ i, 0 ≤ w i) (vNonnegative : ∀ a, 0 ≤ v a)
    (normalization : ∑ a, v a = 1)
    (nontrivial : 0 < (∑ a ∈ band, v a) ∧ (∑ a ∈ band, v a) < 1)
    (jointLimit : Tendsto (fun S : Finset (ι × Area) =>
      ∑ z ∈ S, w z.1 * v z.2 * ((if z.2 ∈ band then 1 else 0) - ∑ a ∈ band, v a))
      atTop (𝓝 (0 : ℝ))) :
    Summable w := by
  classical
  let p := ∑ a ∈ band, v a
  let f := fun (z : ι × Area) => w z.1 * v z.2 * ((if z.2 ∈ band then 1 else 0) - p)
  have outside : ∃ a, a ∉ band ∧ 0 < v a := by
    by_contra! h
    have hsum : (∑ a ∈ band, v a) = ∑ a, v a :=
      Finset.sum_subset (Finset.subset_univ band) (fun a _ ha => le_antisymm (h a ha) (vNonnegative a))
    rw [normalization] at hsum
    exact nontrivial.2.ne hsum
  obtain ⟨a₀, out, positive⟩ := outside
  let c := p * v a₀
  have cpos : 0 < c := mul_pos nontrivial.1 positive
  have eventualSmall := Metric.tendsto_nhds.mp jointLimit 1 zero_lt_one
  obtain ⟨S₀, after⟩ := eventually_atTop.mp eventualSmall
  have small (S : Finset (ι × Area)) (includes : S₀ ⊆ S) : |∑ z ∈ S, f z| < 1 := by
    have hh := after S includes
    simpa only [Real.dist_eq, sub_zero] using hh
  let used := S₀.image Prod.fst
  refine summable_of_sum_le (c := 2 / c + ∑ i ∈ used, w i) nonnegative ?_
  intro J
  let extra := (J \ used).image (fun i => (i, a₀))
  have disjoint : Disjoint S₀ extra := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(i, a₀), hz, rfl⟩)
  have sumExtra : (∑ z ∈ extra, f z) = -(c * ∑ i ∈ (J \ used), w i) := by
    unfold extra
    rw [Finset.sum_image (by intro i _ j _ h; exact congrArg Prod.fst h), Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, out, if_false, zero_sub, c]
    ring
  have low := (abs_lt.mp (small (S₀ ∪ extra) Finset.subset_union_left)).1
  have old := (abs_lt.mp (small S₀ (Finset.Subset.refl S₀))).2
  rw [Finset.sum_union disjoint, sumExtra] at low
  have tailBound : (∑ i ∈ (J \ used), w i) ≤ 2 / c := by
    apply (le_div_iff₀ cpos).2
    linarith
  have hitBound : (∑ i ∈ (J ∩ used), w i) ≤ ∑ i ∈ used, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => nonnegative i)
  rw [← Finset.sum_inter_add_sum_sdiff (s := J) (t := used)]
  linarith
