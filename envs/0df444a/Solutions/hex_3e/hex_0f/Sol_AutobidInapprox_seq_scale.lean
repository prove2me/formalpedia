-- Prove2me | solution 1 for AutobidInapprox.seq_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:22:50.162152+00:00
-- url     : https://prove2.me/submissions/d4d06d24-9e1c-4645-8211-b7803febff29

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (η : ℝ) (hη : 0 < η)
    (T : ℕ) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    ((I.scale η).IsSecondPriceSeq T (η * β) m x ↔ I.IsSecondPriceSeq T β m x) ∧
      (I.scale η).seqWelfare T x = η * I.seqWelfare T x ∧
      (I.scale η).seqRevenue T m x = η * I.seqRevenue T m x := by
  have hval : ∀ i j, (I.scale η).val i j = η * I.val i j := fun _ _ => rfl
  have hM : (I.scale η).M = I.M := rfl
  have hbid : ∀ (mm : N → ℝ) i j, (I.scale η).bid mm i j = η * I.bid mm i j := by
    intro mm i j; unfold Instance.bid; rw [hval]; ring
  have hho : ∀ (mm : N → ℝ) i j, (I.scale η).highestOther mm i j = η * I.highestOther mm i j := by
    intro mm i j
    unfold Instance.highestOther
    simp_rw [hbid]
    have := Finset.fold_hom (s := Finset.univ.erase i) (op := (max : ℝ → ℝ → ℝ))
      (op' := (max : ℝ → ℝ → ℝ)) (b := (0 : ℝ)) (f := fun i' => I.bid mm i' j)
      (m := fun y => η * y) (fun a b => mul_max_of_nonneg a b hη.le)
    simpa using this
  have htop : ∀ (mm : N → ℝ) i j, (I.scale η).IsTopBid mm i j ↔ I.IsTopBid mm i j := by
    intro mm i j
    unfold Instance.IsTopBid
    simp_rw [hbid]
    exact forall_congr' fun i' => mul_le_mul_iff_of_pos_left hη
  have hauc : (I.scale η).IsAuctionSeq T m x ↔ I.IsAuctionSeq T m x := by
    unfold Instance.IsAuctionSeq
    simp_rw [hM, htop]
  have hsumv : ∀ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * (I.scale η).val i j =
      η * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
    intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hval]; ring
  have hsump : ∀ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * (I.scale η).highestOther (m t) i j =
      η * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
    intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hho]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold Instance.IsSecondPriceSeq
    rw [hauc]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    rw [hsumv, hsump, ge_iff_le, ge_iff_le]
    constructor
    · intro h
      have h' : η * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j
          - β) ≤ η * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j) := by
        linarith
      exact le_of_mul_le_mul_left h' hη
    · intro h
      nlinarith
  · unfold Instance.seqWelfare
    have : ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * (I.scale η).val i j =
        η * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hval]; ring
    rw [this]; ring
  · unfold Instance.seqRevenue
    have : ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * (I.scale η).highestOther (m t) i j =
        η * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.highestOther (m t) i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hho]; ring
    rw [this]; ring
