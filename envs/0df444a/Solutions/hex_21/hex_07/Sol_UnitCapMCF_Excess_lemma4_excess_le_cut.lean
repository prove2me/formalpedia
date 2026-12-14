-- Prove2me | solution 1 for UnitCapMCF.Excess.lemma4_excess_le_cut
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:58.690716+00:00
-- url     : https://prove2.me/submissions/e4160191-07cf-4fab-bc12-4e77b91a230d

import Mathlib
import Definitions.hex_f2.hex_13.Def_UnitCapMCF_Excess_Setting

open UnitCapMCF.Excess CostScaling.Refine

private lemma excess_on_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f' f : V → V → ℝ)
    (hcirc : CycleCanceling.MinMean.IsCirculation N f')
    (hf : IsPseudoflow N f) (S : Finset V) :
    (∑ v ∈ S, excess N f v) =
      ∑ a ∈ S ×ˢ Sᶜ, if a ∈ N.E then f' a.1 a.2 - f a.1 a.2 else 0 := by
  let d (v w : V) := if (v, w) ∈ N.E then f' v w - f v w else 0
  have hskew (v w : V) : d v w = -d w v := by
    by_cases h : (v, w) ∈ N.E
    · simp only [d, if_pos h, if_pos ((N.symm v w).mp h)]
      rw [hcirc.2.1 v w h, hf.2 v w h, neg_sub_neg, neg_sub]
    · simp [d, h, mt (N.symm v w).mpr h]
  have hrow (v : V) : excess N f v = ∑ w, d v w := by
    rw [← sub_zero (excess N f v), ← hcirc.2.2 v, excess, ← Finset.sum_sub_distrib]
    simp only [d, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    rw [hcirc.2.1 v w h, hf.2 v w h, neg_sub_neg]
  have hinternal : (∑ v ∈ S, ∑ w ∈ S, d v w) = 0 := by
    apply CharZero.eq_neg_self_iff.mp
    calc
      _ = ∑ v ∈ S, ∑ w ∈ S, -d w v :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => hskew v w
      _ = _ := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  rw [Finset.sum_product]
  change _ = ∑ v ∈ S, ∑ w ∈ Sᶜ, d v w
  calc
    _ = ∑ v ∈ S, ((∑ w ∈ S, d v w) + ∑ w ∈ Sᶜ, d v w) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_add_sum_compl, hrow]
    _ = _ := by rw [Finset.sum_add_distrib, hinternal, zero_add]

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (N : CostScaling.Refine.Network V) (f' f : V → V → ℝ)
    (hcirc : CycleCanceling.MinMean.IsCirculation N f')
    (hf : CostScaling.Refine.IsPseudoflow N f)
    (Y : Finset (V × V)) (hY : IsExcessDeficitCut N f' f Y) :
    totalExcess N f ≤ ∑ a ∈ Y, (f' a.1 a.2 - f a.1 a.2) ∧
    (∑ a ∈ Y, (f' a.1 a.2 - f a.1 a.2)) ≤
      ∑ a ∈ Y, CycleCanceling.MinMean.resCap N f a.1 a.2 := by
  classical
  have hcut (a : V × V) (ha : a ∈ Y) :
      a ∈ N.E ∧ f a.1 a.2 < f' a.1 a.2 := Finset.mem_filter.mp (hY.1 ha)
  constructor
  · let R (v w : V) := (v, w) ∈ Eplus N f' f ∧ (v, w) ∉ Y
    let S := Finset.univ.filter (fun w => ∃ v, 0 < excess N f v ∧ Relation.ReflTransGen R v w)
    have hS (w : V) : w ∈ S ↔ ∃ v, 0 < excess N f v ∧ Relation.ReflTransGen R v w := by
      simp [S]
    calc
      totalExcess N f ≤ ∑ v ∈ S, excess N f v := by
        unfold totalExcess
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          exact (hS v).mpr ⟨v, (Finset.mem_filter.mp hv).2, .refl⟩
        · intro w hw _
          obtain ⟨v, hv, hp⟩ := (hS w).mp hw
          exact le_of_not_gt fun hn => hY.2 v w hv hn hp
      _ = ∑ a ∈ S ×ˢ Sᶜ, if a ∈ N.E then f' a.1 a.2 - f a.1 a.2 else 0 :=
        excess_on_boundary N f' f hcirc hf S
      _ ≤ ∑ a ∈ S ×ˢ Sᶜ, if a ∈ Y then f' a.1 a.2 - f a.1 a.2 else 0 := by
        apply Finset.sum_le_sum
        rintro ⟨v, w⟩ ha
        by_cases hy : (v, w) ∈ Y
        · rw [if_pos hy, if_pos (hcut _ hy).1]
        rw [if_neg hy]
        by_cases he : (v, w) ∈ N.E
        · rw [if_pos he]
          apply sub_nonpos.mpr
          apply le_of_not_gt
          intro hlt
          obtain ⟨hv, hw⟩ := Finset.mem_product.mp ha
          obtain ⟨u, hu, hp⟩ := (hS v).mp hv
          exact (Finset.mem_compl.mp hw) ((hS w).mpr
            ⟨u, hu, hp.tail ⟨Finset.mem_filter.mpr ⟨he, hlt⟩, hy⟩⟩)
        · rw [if_neg he]
      _ ≤ ∑ a ∈ Y, (f' a.1 a.2 - f a.1 a.2) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun a ha => (Finset.mem_filter.mp ha).2
        · exact fun a ha _ => sub_nonneg.mpr (hcut a ha).2.le
  · apply Finset.sum_le_sum
    intro a ha
    exact sub_le_sub (hcirc.1 a.1 a.2 (hcut a ha).1) le_rfl
