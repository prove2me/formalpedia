-- Prove2me | solution 1 for LefebvreVariations.steiner_quadruple_system_sixteen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:13:38.851918+00:00
-- url     : https://prove2.me/submissions/7acfb222-719b-4dcf-bb06-73d8c5e39d54

import Definitions.hex_f6.hex_d5.Def_SteinerSystem
import Mathlib

open Finset

namespace SteinerMask

/-- The subset of `Fin n` whose indicator bits are the binary digits of `m`. -/
def toFS (n m : ℕ) : Finset (Fin n) := univ.filter (fun i => m.testBit i.val)

/-- Number of set bits of `x` below `n`. -/
def pc (n x : ℕ) : ℕ := #((range n).filter (fun j => x.testBit j))

/-- The bitmask `∑ i ∈ c, 2 ^ i` of a subset of `Fin n`. -/
def ofFS {n : ℕ} (c : Finset (Fin n)) : ℕ := ∑ j ∈ c.map Fin.valEmbedding, 2 ^ j

def checkSized (n k : ℕ) (L : List ℕ) : Bool := L.all (fun m => pc n m == k)

lemma testBit_ofFS {n : ℕ} (c : Finset (Fin n)) (j : ℕ) :
    (ofFS c).testBit j = true ↔ j ∈ c.map Fin.valEmbedding := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, ofFS, Finset.toFinset_bitIndices_sum_two_pow]

lemma toFS_ofFS {n : ℕ} (c : Finset (Fin n)) : toFS n (ofFS c) = c := by
  ext i
  simp [toFS, testBit_ofFS, Fin.val_inj]

lemma ofFS_lt {n : ℕ} (c : Finset (Fin n)) : ofFS c < 2 ^ n :=
  Nat.geomSum_lt le_rfl (by simp)

lemma map_toFS (n m : ℕ) :
    (toFS n m).map Fin.valEmbedding = (range n).filter (fun j => m.testBit j) := by
  ext j
  simp only [toFS, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hj, hb⟩
    exact ⟨⟨j, hj⟩, hb, rfl⟩

lemma card_toFS (n m : ℕ) : #(toFS n m) = pc n m := by
  rw [pc, ← map_toFS, card_map]

lemma subset_toFS_iff {n : ℕ} (c : Finset (Fin n)) (m : ℕ) :
    c ⊆ toFS n m ↔ ofFS c &&& m = ofFS c := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases hx : (ofFS c).testBit j
    · rfl
    · have hj : j ∈ c.map Fin.valEmbedding := (testBit_ofFS c j).mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      have := h hi
      simp only [toFS, mem_filter, mem_univ, true_and] at this
      simp [this]
  · intro h i hi
    have hx : (ofFS c).testBit i = true :=
      (testBit_ofFS c i).mpr (mem_map_of_mem _ hi)
    rw [← h, Nat.testBit_land] at hx
    simp only [toFS, mem_filter, mem_univ, true_and]
    simp only [Bool.and_eq_true] at hx
    exact hx.2

lemma sized_of_check {n k : ℕ} (L : List ℕ) (h : checkSized n k L = true) :
    ∀ b ∈ (L.map (toFS n)).toFinset, #b = k := by
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have := List.all_eq_true.mp h m hm
  rw [card_toFS]
  simpa using this

/-- Exactly one mask in `L` contains all bits of `x`. -/
def good (L : List ℕ) (x : ℕ) : Bool := (L.filter (fun m => x &&& m == x)).length == 1

def m3 (i j k : ℕ) : ℕ := 2 ^ i + 2 ^ j + 2 ^ k

/-- `good` holds for every 3-bit mask `2^i + 2^j + 2^k` with `i < j < k < n`. -/
def checkCover3 (n : ℕ) (L : List ℕ) : Bool :=
  (List.range n).all fun k => (List.range k).all fun j => (List.range j).all fun i =>
    good L (m3 i j k)

lemma good_of_check3 {n : ℕ} {L : List ℕ} (h : checkCover3 n L = true) {a b d : ℕ}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : a < n) (hb : b < n) (hd : d < n) :
    good L (m3 a b d) = true := by
  have key : ∀ i j k, i < j → j < k → k < n → good L (m3 i j k) = true := by
    intro i j k hij hjk hk
    simp only [checkCover3, List.all_eq_true, List.mem_range] at h
    exact h k hk j hjk i hij
  have e1 : ∀ x y z, m3 x y z = m3 y x z := by intros; simp only [m3]; ring
  have e2 : ∀ x y z, m3 x y z = m3 x z y := by intros; simp only [m3]; ring
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne had with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbd with h3 | h3
  · exact key a b d h1 h3 hd
  · rw [e2]; exact key a d b h2 h3 hb
  · omega
  · rw [e2, e1]; exact key d a b h2 h1 hb
  · rw [e1]; exact key b a d h1 h2 hd
  · omega
  · rw [e1, e2]; exact key b d a h3 h2 ha
  · rw [e1, e2, e1]; exact key d b a h3 h1 ha

lemma ofFS_three {n : ℕ} (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ofFS ({a, b, d} : Finset (Fin n)) = m3 a.val b.val d.val := by
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have had' : a.val ≠ d.val := Fin.val_ne_of_ne had
  have hbd' : b.val ≠ d.val := Fin.val_ne_of_ne hbd
  simp [ofFS, m3, Finset.sum_insert, hab', had', hbd', add_assoc]

lemma cover_of_good {n : ℕ} (L : List ℕ) (c : Finset (Fin n)) (h1 : good L (ofFS c) = true) :
    ∃! b ∈ (L.map (toFS n)).toFinset, c ⊆ b := by
  simp only [good, beq_iff_eq] at h1
  obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp h1
  have hmem : m ∈ L.filter (fun m => ofFS c &&& m == ofFS c) := by rw [hm]; simp
  rw [List.mem_filter, beq_iff_eq] at hmem
  refine ⟨toFS n m, ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hmem.1),
    (subset_toFS_iff c m).mpr hmem.2⟩, ?_⟩
  rintro b' ⟨hb', hcb'⟩
  obtain ⟨m', hm'L, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb')
  have : m' ∈ L.filter (fun m => ofFS c &&& m == ofFS c) :=
    List.mem_filter.mpr ⟨hm'L, beq_iff_eq.mpr ((subset_toFS_iff c m').mp hcb')⟩
  rw [hm, List.mem_singleton] at this
  rw [this]

lemma cover_of_check3 {n : ℕ} (L : List ℕ) (h : checkCover3 n L = true)
    (c : Finset (Fin n)) (hc : #c = 3) : ∃! b ∈ (L.map (toFS n)).toFinset, c ⊆ b := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hc
  apply cover_of_good
  rw [ofFS_three a b d hab had hbd]
  exact good_of_check3 h (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne had) (Fin.val_ne_of_ne hbd)
    a.isLt b.isLt d.isLt

end SteinerMask

/-- Bitmasks of the 140 blocks. -/
def sqs16Masks : List ℕ := [15, 51, 195, 771, 3075, 12291, 49155, 85, 165, 1285, 2565, 20485, 40965, 153, 105, 2313, 1545, 36873, 24585, 4369, 8721, 17425, 34833, 8481, 4641, 33825, 18465, 16705, 33345, 5185, 10305, 33153, 17025, 9345, 6273, 150, 102, 2310, 1542, 36870, 24582, 90, 170, 1290, 2570, 20490, 40970, 8466, 4626, 33810, 18450, 4386, 8738, 17442, 34850, 33090, 16962, 9282, 6210, 16770, 33410, 5250, 10370, 60, 204, 780, 3084, 12300, 49164, 16660, 33300, 5140, 10260, 33060, 16932, 9252, 6180, 4420, 8772, 17476, 34884, 8580, 4740, 33924, 18564, 33048, 16920, 9240, 6168, 16680, 33320, 5160, 10280, 8520, 4680, 33864, 18504, 4488, 8840, 17544, 34952, 240, 816, 3120, 12336, 49200, 1360, 2640, 20560, 41040, 2448, 1680, 37008, 24720, 2400, 1632, 36960, 24672, 1440, 2720, 20640, 41120, 960, 3264, 12480, 49344, 3840, 13056, 49920, 21760, 42240, 39168, 26880, 38400, 26112, 23040, 43520, 15360, 52224, 61440]

lemma sqs16_sized_check : SteinerMask.checkSized 16 4 sqs16Masks = true := by decide +kernel

lemma sqs16_cover_check : SteinerMask.checkCover3 16 sqs16Masks = true := by decide +kernel

theorem solution : Nonempty (SteinerSystem 16 4 3) :=
  ⟨{ blocks := (sqs16Masks.map (SteinerMask.toFS 16)).toFinset,
      sized := SteinerMask.sized_of_check sqs16Masks sqs16_sized_check,
      cover := SteinerMask.cover_of_check3 sqs16Masks sqs16_cover_check }⟩
