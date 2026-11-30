-- Prove2me | solution 1 for ThreeSumFuture.weighted_raw_batch_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:50:54.558268+00:00
-- url     : https://prove2.me/submissions/ca4be940-782a-4d2a-aedc-85b751b2ad9d

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

open scoped BigOperators

set_option maxHeartbeats 1500000

theorem solution {Z P : Type} [Fintype Z] [Fintype P] [DecidableEq Z] [DecidableEq P]
    (neighbors : P → Finset Z) (weight : Z → ℕ) (m t D cap lower : ℕ)
    (hm : 0 < m) (hdeg : ∀ p, (neighbors p).card ≤ D) (hcap : ∀ z, weight z ≤ cap)
    (hbudget : (Fintype.card Z).choose m * lower +
      Fintype.card P * (D.choose t * (Fintype.card Z - t).choose (m - t)) * (m * cap) <
      (Fintype.card Z - 1).choose (m - 1) * (∑ z, weight z)) :
    ∃ batch : Finset Z, batch.card = m ∧ (∀ p, ((neighbors p) ∩ batch).card < t) ∧
      lower < ∑ z ∈ batch, weight z := by
  classical
  let U := (Finset.univ : Finset Z)
  let completions (small : Finset Z) :=
    ((U \ small).powersetCard (m - t)).image (fun rest => small ∪ rest)
  let badFor (p : P) := ((neighbors p).powersetCard t).biUnion completions
  let bad := (Finset.univ : Finset P).biUnion badFor
  have hext (small : Finset Z) (hs : small.card = t) :
      (completions small).card ≤ (Fintype.card Z - t).choose (m - t) := by
    calc
      _ ≤ ((U \ small).powersetCard (m - t)).card := Finset.card_image_le
      _ = _ := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ small),
          Finset.card_univ, hs]
  have hbadFor (p : P) :
      (badFor p).card ≤ D.choose t * (Fintype.card Z - t).choose (m - t) := by
    calc
      _ ≤ ∑ small ∈ (neighbors p).powersetCard t, (completions small).card := Finset.card_biUnion_le
      _ ≤ ∑ _small ∈ (neighbors p).powersetCard t, (Fintype.card Z - t).choose (m - t) := by
        exact Finset.sum_le_sum fun small hs => hext small (Finset.mem_powersetCard.mp hs).2
      _ = (neighbors p).card.choose t * (Fintype.card Z - t).choose (m - t) := by
        simp [Finset.card_powersetCard]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_choose t (hdeg p))
  have hbad : bad.card ≤ Fintype.card P * (D.choose t * (Fintype.card Z - t).choose (m - t)) := by
    calc
      _ ≤ ∑ p : P, (badFor p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : P, D.choose t * (Fintype.card Z - t).choose (m - t) := by
        exact Finset.sum_le_sum fun p _ => hbadFor p
      _ = _ := by simp
  have hsmall (batch : Finset Z) (hb : batch ∈ U.powersetCard m)
      (hout : batch ∉ bad) (p : P) : ((neighbors p) ∩ batch).card < t := by
    have hbsize := (Finset.mem_powersetCard.mp hb).2
    by_contra! h
    obtain ⟨w, hw, hwt⟩ := Finset.exists_subset_card_eq h
    have hwn : w ⊆ neighbors p := fun x hx => (Finset.mem_inter.mp (hw hx)).1
    have hwb : w ⊆ batch := fun x hx => (Finset.mem_inter.mp (hw hx)).2
    have hrest : batch \ w ∈ (U \ w).powersetCard (m - t) := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, by rw [Finset.card_sdiff_of_subset hwb, hbsize, hwt]⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    apply hout
    apply Finset.mem_biUnion.mpr
    refine ⟨p, Finset.mem_univ p, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_powersetCard.mpr ⟨hwn, hwt⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨batch \ w, hrest, Finset.union_sdiff_of_subset hwb⟩
  let all := U.powersetCard m
  have hContains (z : Z) :
      (all.filter fun b => z ∈ b).card = (Fintype.card Z - 1).choose (m - 1) := by
    let small := (U.erase z).powersetCard (m-1)
    have heq : all.filter (fun b => z ∈ b) = small.image (insert z) := by
      ext b
      constructor
      · intro hb'
        obtain ⟨hb,hzb⟩ := Finset.mem_filter.mp hb'
        refine Finset.mem_image.mpr ⟨b.erase z, ?_, Finset.insert_erase hzb⟩
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_, by rw [Finset.card_erase_of_mem hzb, (Finset.mem_powersetCard.mp hb).2]⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · intro hb
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
        have hs' := Finset.mem_powersetCard.mp hs
        have hz : z ∉ s := fun h => (Finset.mem_erase.mp (hs'.1 h)).1 rfl
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hz, hs'.2]
        omega
    have hinj : Set.InjOn (insert z : Finset Z → Finset Z) (small : Set (Finset Z)) := by
      intro s hs a ha he
      have hnot (b : Finset Z) (hb : b ∈ small) : z ∉ b :=
        fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hb).1 h)).1 rfl
      have herase (b : Finset Z) (hz : z ∉ b) : (insert z b).erase z = b := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne,heq | hx⟩
          · exact (hne heq).elim
          · exact hx
        · intro hx
          exact ⟨fun heq => hz (heq ▸ hx), Or.inr hx⟩
      have hh := congrArg (fun b : Finset Z => b.erase z) he
      simpa only [herase s (hnot s hs), herase a (hnot a ha)] using hh
    rw [heq, Finset.card_image_of_injOn hinj]
    change ((U.erase z).powersetCard (m-1)).card = _
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hSum : (∑ b ∈ all, ∑ z ∈ b, weight z) =
      (Fintype.card Z - 1).choose (m - 1) * ∑ z, weight z := by
    calc
      _ = ∑ b ∈ all, ∑ z : Z, if z ∈ b then weight z else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.sum_filter]
        congr 1
        ext z
        simp
      _ = ∑ z : Z, ∑ b ∈ all, if z ∈ b then weight z else 0 := Finset.sum_comm
      _ = ∑ z : Z, ((Fintype.card Z - 1).choose (m - 1)) * weight z := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.sum_filter, Finset.sum_const, hContains]
        rfl
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hExists : ∃ b ∈ all, b ∉ bad ∧ lower < ∑ z ∈ b, weight z := by
    by_contra! hb
    have hUpper (b : Finset Z) (hba : b ∈ all) :
        (∑ z ∈ b, weight z) ≤ lower + (if b ∈ bad then m * cap else 0) := by
      by_cases hz : b ∈ bad
      · rw [if_pos hz]
        have hle : (∑ z ∈ b, weight z) ≤ m*cap := by
          calc
            _ ≤ ∑ _z ∈ b, cap := Finset.sum_le_sum (fun z _ => hcap z)
            _ = _ := by simp [(Finset.mem_powersetCard.mp hba).2]
        omega
      · simpa [hz] using hb b hba hz
    have hTotal :
        (∑ b ∈ all, ∑ z ∈ b, weight z) ≤
          (Fintype.card Z).choose m * lower +
            Fintype.card P * (D.choose t * (Fintype.card Z - t).choose (m - t)) * (m * cap) := by
      calc
        _ ≤ ∑ b ∈ all, (lower + if b ∈ bad then m*cap else 0) :=
          Finset.sum_le_sum hUpper
        _ = (Fintype.card Z).choose m * lower + (all.filter fun b => b ∈ bad).card * (m*cap) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, all, U,
            Finset.card_powersetCard, Finset.card_univ]
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_trans
          (Finset.card_le_card (fun b hb => (Finset.mem_filter.mp hb).2)) hbad)) _
    rw [hSum] at hTotal
    exact (not_lt_of_ge hTotal) hbudget
  obtain ⟨b,hb,hgood,hweight⟩ := hExists
  exact ⟨b,(Finset.mem_powersetCard.mp hb).2,hsmall b hb hgood,hweight⟩
