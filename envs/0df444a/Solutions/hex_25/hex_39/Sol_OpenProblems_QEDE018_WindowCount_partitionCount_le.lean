-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.partitionCount_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:45:01.552115+00:00
-- url     : https://prove2.me/submissions/9124b787-fc9f-420d-b8af-f64a87b3439c

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window
import Theorems.hex_f8.hex_0c.Thm_OpenProblems_QEDE018_WindowCount_almostCommutingPairs_le

/-!
# Counting admissible window partitions

The code for a partition records the two permutations and a padded word. Each occupied
position stores an exceptional slot together with a representative of its block.
The nonempty fibers recover the exceptional blocks. On the remaining outgoing slots,
the permutations recover the horizontal and vertical pairs.
-/

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators

private def exceptionalBlocks {m : ℕ} (Q : Blocks m) : Blocks m :=
  Q.filter (fun B => B.card ≠ 2)

private def recoverBlocks {m : ℕ} (r u : Perm m) (P : Blocks m) : Blocks m :=
  P ∪ ((Finset.univ.filter (fun s : Fin m => (s, 1) ∉ P.biUnion id)).image (hBlock r)) ∪
    ((Finset.univ.filter (fun s : Fin m => (s, 0) ∉ P.biUnion id)).image (vBlock u))

private theorem blocks_eq_of_shared_slot {m : ℕ} {Q : Blocks m} (hp : part Q)
    {B C : Finset (Slot m)} {z : Slot m} (hB : B ∈ Q) (hC : C ∈ Q)
    (hzB : z ∈ B) (hzC : z ∈ C) : B = C := by
  obtain ⟨A, _, hu⟩ := hp.2 z
  exact (hu B ⟨hB, hzB⟩).trans (hu C ⟨hC, hzC⟩).symm

private theorem horizontal_block_of_east_slot {m : ℕ} (r u : Perm m) (s : Fin m) {B : Finset (Slot m)}
    (hz : (s, 1) ∈ B)
    (h : (∃ t, B = hBlock r t) ∨ (∃ t, B = vBlock u t)) : B = hBlock r s := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [hBlock] at hz
    subst t
    rfl
  · simp [vBlock] at hz

private theorem vertical_block_of_north_slot {m : ℕ} (r u : Perm m) (s : Fin m) {B : Finset (Slot m)}
    (hz : (s, 0) ∈ B)
    (h : (∃ t, B = hBlock r t) ∨ (∃ t, B = vBlock u t)) : B = vBlock u s := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [hBlock] at hz
  · simp [vBlock] at hz
    subst t
    rfl

/-- A partition is determined by its exceptional blocks and any compatible pair
of completed horizontal and vertical permutations. -/
private theorem recover_partition {m : ℕ} (Q : Blocks m) (r u : Perm m)
    (hp : part Q)
    (hpairs : ∀ B ∈ Q, B.card = 2 → (∃ s, B = hBlock r s) ∨ (∃ s, B = vBlock u s)) :
    recoverBlocks r u (exceptionalBlocks Q) = Q := by
  classical
  have regular (z : Slot m) (hz : z ∉ (exceptionalBlocks Q).biUnion id) :
      ∃ B ∈ Q, z ∈ B ∧ B.card = 2 := by
    obtain ⟨B, ⟨hB, hzB⟩, _⟩ := hp.2 z
    refine ⟨B, hB, hzB, ?_⟩
    by_contra hn
    exact hz (Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hn⟩, hzB⟩)
  have outside (B : Finset (Slot m)) (hB : B ∈ Q) (hc : B.card = 2)
      (z : Slot m) (hzB : z ∈ B) : z ∉ (exceptionalBlocks Q).biUnion id := by
    intro hz
    obtain ⟨C, hC, hzC⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hCQ, hn⟩ := Finset.mem_filter.mp hC
    exact hn ((blocks_eq_of_shared_slot hp hCQ hB hzC hzB) ▸ hc)
  ext B
  simp only [recoverBlocks, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    exceptionalBlocks]
  constructor
  · rintro ((⟨hB, _⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact hB
    · obtain ⟨C, hC, hzC, hc⟩ := regular (s, 1) (Finset.mem_filter.mp hs).2
      rwa [← horizontal_block_of_east_slot r u s hzC (hpairs C hC hc)]
    · obtain ⟨C, hC, hzC, hc⟩ := regular (s, 0) (Finset.mem_filter.mp hs).2
      rwa [← vertical_block_of_north_slot r u s hzC (hpairs C hC hc)]
  · intro hB
    by_cases hc : B.card = 2
    · rcases hpairs B hB hc with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · have hs := outside _ hB hc (s, 1) (by simp [hBlock])
        exact Or.inl (Or.inr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
      · have hs := outside _ hB hc (s, 0) (by simp [vBlock])
        exact Or.inr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨hB, hc⟩)

/-- Each singletoncontributes one exceptional slot; a block of size at least three
contributes at most three times its excess. -/
private theorem exceptionalSlots_card_le {m : ℕ} (Q : Blocks m) :
    ((exceptionalBlocks Q).biUnion id).card ≤ singles Q + 3 * excess Q := by
  classical
  calc
    _ ≤ ∑ B ∈ exceptionalBlocks Q, B.card := Finset.card_biUnion_le
    _ = ∑ B ∈ Q, (if B.card ≠ 2 then B.card else 0) := by
      rw [exceptionalBlocks, Finset.sum_filter]
    _ ≤ ∑ B ∈ Q, ((if B.card = 1 then 1 else 0) + 3 * (B.card - 2)) := by
      apply Finset.sum_le_sum
      intro B _
      split_ifs <;> omega
    _ = singles Q + 3 * excess Q := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      simp only [singles, excess, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

private def exceptionalFiber {m b : ℕ} (w : Fin b → Option (Slot m × Slot m))
    (r : Slot m) : Finset (Slot m) := by
  classical
  exact Finset.univ.filter (fun z => ∃ i, w i = some (z, r))

private def exceptionalFamily {m b : ℕ} (w : Fin b → Option (Slot m × Slot m)) :
    Blocks m := by
  classical
  exact (Finset.univ.image (exceptionalFiber w)).filter Finset.Nonempty

private theorem mem_exceptionalFiber {m b : ℕ} (w : Fin b → Option (Slot m × Slot m))
    (z r : Slot m) : z ∈ exceptionalFiber w r ↔ ∃ i, w i = some (z, r) := by
  classical
  simp only [exceptionalFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A disjoint family of nonempty blocks of total support at most b
can be recovered from a padded word of slot-representative pairs. -/
private theorem exists_exceptional_word {m b : ℕ} (E : Blocks m)
    (hn : ∀ B ∈ E, B.Nonempty)
    (hd : ∀ B ∈ E, ∀ C ∈ E, ∀ z ∈ B, z ∈ C → B = C)
    (hb : (E.biUnion id).card ≤ b) :
    ∃ w : Fin b → Option (Slot m × Slot m), exceptionalFamily w = E := by
  classical
  let S := E.biUnion id
  have hs : ∀ z : S, ∃ B : E, (z : Slot m) ∈ (B : Finset (Slot m)) := by
    intro z
    obtain ⟨B, hB, hz⟩ := Finset.mem_biUnion.mp z.property
    exact ⟨⟨B, hB⟩, hz⟩
  let block : S → E := fun z => Classical.choose (hs z)
  have hblock (z : S) : (z : Slot m) ∈ (block z : Finset (Slot m)) :=
    Classical.choose_spec (hs z)
  let rep : E → Slot m := fun B => Classical.choose (hn B B.property)
  have hrep (B : E) : rep B ∈ (B : Finset (Slot m)) :=
    Classical.choose_spec (hn B B.property)
  have hrepinj : Function.Injective rep := by
    intro B C h
    apply Subtype.ext
    exact hd B B.property C C.property (rep B) (hrep B) (h ▸ hrep C)
  let g : Fin S.card ≃ S := S.equivFin.symm
  let w : Fin b → Option (Slot m × Slot m) := fun i =>
    if hi : i.val < S.card then
      some ((g ⟨i.val, hi⟩ : S), rep (block (g ⟨i.val, hi⟩)))
    else none
  have hw (z r : Slot m) :
      (∃ i, w i = some (z, r)) ↔
        ∃ B : E, z ∈ (B : Finset (Slot m)) ∧ r = rep B := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i.val < S.card
      · have he : ((g ⟨i.val, h⟩ : S) : Slot m) = z ∧
            rep (block (g ⟨i.val, h⟩)) = r := by
          simpa only [w, dif_pos h, Option.some.injEq, Prod.mk.injEq] using hi
        exact ⟨block (g ⟨i.val, h⟩), he.1 ▸ hblock _, he.2.symm⟩
      · simp only [w, dif_neg h, reduceCtorEq] at hi
    · rintro ⟨B, hz, hr⟩
      let a : S := ⟨z, Finset.mem_biUnion.mpr ⟨B, B.property, hz⟩⟩
      have hba : block a = B := by
        apply Subtype.ext
        exact hd (block a) (block a).property B B.property z (hblock a) hz
      let j := g.symm a
      let i : Fin b := ⟨j.val, lt_of_lt_of_le j.isLt hb⟩
      have hj : i.val < S.card := j.isLt
      have hgi : g ⟨i.val, hj⟩ = a := g.apply_symm_apply a
      refine ⟨i, ?_⟩
      simp only [w, dif_pos hj, hgi, hba, hr]
      rfl
  have hf (B : E) : exceptionalFiber w (rep B) = (B : Finset (Slot m)) := by
    ext z
    rw [mem_exceptionalFiber, hw]
    constructor
    · rintro ⟨C, hz, h⟩
      exact (hrepinj h).symm ▸ hz
    · intro hz
      exact ⟨B, hz, rfl⟩
  refine ⟨w, ?_⟩
  ext B
  change B ∈ (Finset.univ.image (exceptionalFiber w)).filter Finset.Nonempty ↔ B ∈ E
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨r, _, hr⟩, hB⟩
    obtain ⟨z, hz⟩ := hB
    rw [← hr, mem_exceptionalFiber, hw] at hz
    obtain ⟨C, _, hC⟩ := hz
    rw [← hr, hC, hf]
    exact C.property
  · intro hB
    exact ⟨⟨rep ⟨B, hB⟩, Finset.mem_univ _, hf ⟨B, hB⟩⟩, hn B hB⟩

/-- Each exceptional entry holds two slots or a padding symbol. -/
private theorem exceptional_words_card_le (m b : ℕ) (hm : 1 ≤ m) :
    Nat.card (Fin b → Option (Slot m × Slot m)) ≤ (8 * m) ^ (2 * b) := by
  rw [Nat.card_fun, Nat.card_fin, pow_mul]
  apply Nat.pow_le_pow_left
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hm hm]

/-- The pair and exceptional-word bounds give the stated exponent. -/
private theorem partition_code_card_le (m D e : ℕ) (hm : 1 ≤ m)
    (hp : Nat.card {p : Perm m × Perm m // disagreements p.1 p.2 ≤ D + 2 * (4 * D + 3 * e)} ≤
      m.factorial * profileBound m * (1 + m) ^ (D + 2 * (4 * D + 3 * e))) :
    Nat.card ({p : Perm m × Perm m // disagreements p.1 p.2 ≤ D + 2 * (4 * D + 3 * e)} ×
      (Fin (4 * D + 3 * e) → Option (Slot m × Slot m))) ≤
      m.factorial * profileBound m * (8 * m) ^ (17 * D + 12 * e) := by
  let b := 4 * D + 3 * e
  let t := D + 2 * b
  rw [Nat.card_prod]
  calc
    _ ≤ (m.factorial * profileBound m * (8 * m) ^ t) * (8 * m) ^ (2 * b) :=
      Nat.mul_le_mul (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t)))
        (exceptional_words_card_le m b hm)
    _ = _ := by
      rw [Nat.mul_assoc, ← pow_add]
      show m.factorial * profileBound m * (8 * m) ^ (t + 2 * b) = _
      congr 2
      dsimp [t, b]
      omega

/-- The chosen permutations and padded list of exceptional slot pairs determine the partition. -/
private theorem partition_card_le_codes (m D e : ℕ) :
    Nat.card {Q : Blocks m // admissible Q D e} ≤
      Nat.card ({p : Perm m × Perm m // disagreements p.1 p.2 ≤ D + 2 * (4 * D + 3 * e)} ×
        (Fin (4 * D + 3 * e) → Option (Slot m × Slot m))) := by
  classical
  let Pair := {p : Perm m × Perm m // disagreements p.1 p.2 ≤ D + 2 * (4 * D + 3 * e)}
  let Word := Fin (4 * D + 3 * e) → Option (Slot m × Slot m)
  let decode (c : Pair × Word) := recoverBlocks c.1.val.1 c.1.val.2 (exceptionalFamily c.2)
  have covers (Q : {Q : Blocks m // admissible Q D e}) :
      ∃ c : Pair × Word, decode c = Q.val := by
    obtain ⟨hp, hs, he, r, u, hru, hblocks⟩ := Q.property
    let E := exceptionalBlocks Q.val
    have hmem {B} (hB : B ∈ E) : B ∈ Q.val := (Finset.mem_filter.mp hB).1
    have hd : ∀ B ∈ E, ∀ C ∈ E, ∀ z ∈ B, z ∈ C → B = C := by
      intro B hB C hC z hzB hzC
      exact blocks_eq_of_shared_slot hp (hmem hB) (hmem hC) hzB hzC
    have hb : (E.biUnion id).card ≤ 4 * D + 3 * e := by
      have h := exceptionalSlots_card_le Q.val
      rw [he] at h
      exact h.trans (Nat.add_le_add_right hs _)
    obtain ⟨w, hw⟩ := exists_exceptional_word E (fun B hB => hp.1 B (hmem hB)) hd hb
    refine ⟨(⟨(r, u), hru⟩, w), ?_⟩
    change recoverBlocks r u (exceptionalFamily w) = Q.val
    rw [hw]
    exact recover_partition Q.val r u hp hblocks
  choose encode hdecode using covers
  apply Nat.card_le_card_of_injective encode
  intro Q Q' h
  exact Subtype.ext ((hdecode Q).symm.trans ((congrArg decode h).trans (hdecode Q')))

/-- Count admissible partitions by their two permutations and their exceptional blocks. -/
theorem partitionCount_le (m D e : ℕ) (hm : 1 ≤ m) :
    Nat.card {Q : Blocks m // admissible Q D e} ≤
      m.factorial * profileBound m * (8 * m) ^ (17 * D + 12 * e) := by
  exact (partition_card_le_codes m D e).trans
    (partition_code_card_le m D e hm (almostCommutingPairs_le m _ hm))

end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018 OpenProblems.QEDE018.WindowCount in
theorem solution (m D e : ℕ) (hm : 1 ≤ m) :
    Nat.card {Q : Blocks m // admissible Q D e} ≤
      m.factorial * profileBound m * (8 * m) ^ (17 * D + 12 * e) :=
  partitionCount_le m D e hm
