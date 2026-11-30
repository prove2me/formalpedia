-- Prove2me | Definitions.hex_7a.hex_a5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_C
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:51.885264+00:00
-- url     : https://prove2.me/theorems/7aa5e7c0-aa1f-5573-a551-6204ef0bfaed
-- title:
--   ENUM library C: half lists as decoded codes, bucket joins, and the bucket test of the meet-in-the-middle enumeration
-- statement:
--   Supporting mathematics for the enumeration step of Lemma 2.7 (p. 13). Vectors with entries in $\{-1,0,1\}$ on one interval and in $\{0,1\}$ on another are indexed by base-3 and base-2 codes; the list of codes with at most $w$ nonzero ternary digits enumerates each half list exactly once. The left list $\{0,1\}^{n/3+\ell}\times 0^{2n/3-\ell}$ and the right list (exactly $w$ nonzero prefix entries) are the sums of their two half lists. The bucket join scans, for each element of the second half list, the residue buckets $(P-u_2) \bmod P$ and $(2P-1-u_2) \bmod P$ with $P=p/q$; every pair with $(x_1+x_2) \bmod p<q$ is scanned, the scanned pairs are exactly the pairs counted by `scanLeft`/`scanRight`, and the surviving pairs enumerate the surviving records. Finally $N_{\rm sum}$ equals the number of distinct keys of the binary codes of the prefix.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Digits -/

/-- Digit value: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def val (d : ℕ) : ℤ := (d : ℤ) - 3 * ((d : ℤ) / 2)

/-- The `j`-th base-`b` digit of `c`. -/
def dig (b c j : ℕ) : ℕ := c / b ^ j % b

/-- Nonzero indicator of a digit `< 3`. -/
def nzd (d : ℕ) : ℕ := (d + 1) / 2

theorem val_abs_le (d : ℕ) (hd : d < 3) : |val d| ≤ 1 := by
  unfold val; interval_cases d <;> norm_num

theorem dig_lt (b c j : ℕ) (hb : 0 < b) : dig b c j < b := Nat.mod_lt _ hb

theorem div_pow_succ' (c b k : ℕ) : c / b ^ (k + 1) = c / b ^ k / b := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem val_inj {d e : ℕ} (hd : d < 3) (he : e < 3) (h : val d = val e) : d = e := by
  unfold val at h; interval_cases d <;> interval_cases e <;> simp_all

theorem val_ne_zero_iff {d : ℕ} (hd : d < 3) : val d ≠ 0 ↔ d ≠ 0 := by
  unfold val; interval_cases d <;> simp

theorem nzd_eq {d : ℕ} (hd : d < 3) : nzd d = if d = 0 then 0 else 1 := by
  unfold nzd; interval_cases d <;> simp

/-- Two numbers below `b^m` with the same first `m` digits are equal. -/
theorem eq_of_dig_eq (b : ℕ) (hb : 0 < b) : ∀ (m x y : ℕ), x < b ^ m → y < b ^ m →
    (∀ j < m, dig b x j = dig b y j) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | m + 1, x, y, hx, hy, h => by
    have h0 := h 0 (by omega)
    simp only [dig, pow_zero, Nat.div_one] at h0
    have ih := eq_of_dig_eq b hb m (x / b) (y / b)
      (by rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at hx; exact hx)
      (by rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at hy; exact hy)
      (fun j hj => by
        have := h (j + 1) (by omega)
        simp only [dig] at this ⊢
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
    rw [← Nat.div_add_mod x b, ← Nat.div_add_mod y b, ih, h0]

/-- Every digit string of length `m` is realized by a number below `b^m`. -/
theorem exists_of_digs (b : ℕ) (hb : 0 < b) : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j, f j < b) →
    ∃ x < b ^ m, ∀ j < m, dig b x j = f j
  | 0, f, _ => ⟨0, by simp, fun j hj => absurd hj (by omega)⟩
  | m + 1, f, hf => by
    obtain ⟨y, hy, hyd⟩ := exists_of_digs b hb m (fun j => f (j + 1)) (fun j => hf _)
    refine ⟨f 0 + b * y, ?_, fun j hj => ?_⟩
    · have := hf 0
      rw [pow_succ']; nlinarith
    · rcases j with _ | j
      · simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
      · simp only [dig] at hyd ⊢
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : (f 0 + b * y) / b = y := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0)]; ring
        rw [this]; exact hyd j (by omega)

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Half lists as decoded codes -/

/-- The vector with ternary code `tc` on `[t0, t0+tl)` and binary code `bc` on `[b0, b0+bl)`. -/
def hvec (n t0 tl b0 bl tc bc : ℕ) : Fin n → ℤ := fun i =>
  if t0 ≤ i.val ∧ i.val < t0 + tl then val (dig 3 tc (i.val - t0))
  else if b0 ≤ i.val ∧ i.val < b0 + bl then val (dig 2 bc (i.val - b0)) else 0

/-- Ternary on `[t0, t0+tl)`, binary on `[b0, b0+bl)`, zero elsewhere, at most `w` nonzero
prefix entries. -/
def HS (n t0 tl b0 bl w : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i : Fin n => if t0 ≤ i.val ∧ i.val < t0 + tl then ({-1, 0, 1} : Finset ℤ)
    else if b0 ≤ i.val ∧ i.val < b0 + bl then {0, 1} else {0}).filter fun v => prefixNnz v ≤ w

/-- Number of nonzero ternary digits among the first `tl`. -/
def tnz (tl tc : ℕ) : ℕ := ∑ j ∈ Finset.range tl, nzd (dig 3 tc j)

/-- The ternary codes with at most `w` nonzero digits, in increasing order. -/
def tcodes (tl w : ℕ) : List ℕ := (List.range (3 ^ tl)).filter (fun c => tnz tl c ≤ w)

/-- The `k`-th element of a half list. -/
def helem (n t0 tl b0 bl w k : ℕ) : Fin n → ℤ :=
  hvec n t0 tl b0 bl ((tcodes tl w).getD (k / 2 ^ bl) 0) (k % 2 ^ bl)

/-- The number of elements of a half list. -/
def hlen (tl bl w : ℕ) : ℕ := (tcodes tl w).length * 2 ^ bl

def hlist (n t0 tl b0 bl w : ℕ) : List (Fin n → ℤ) :=
  (List.range (hlen tl bl w)).map (helem n t0 tl b0 bl w)

/-- Admissible half-list descriptors. -/
def HGood (n t0 tl b0 bl w : ℕ) : Prop :=
  (t0 + tl ≤ b0 ∨ b0 + bl ≤ t0) ∧ t0 + tl ≤ n ∧ b0 + bl ≤ n ∧
    ((t0 + tl ≤ n / 3 ∧ n / 3 ≤ b0) ∨ (tl = 0 ∧ n ≤ w))

theorem dig2_lt (c j : ℕ) : dig 2 c j < 2 := dig_lt 2 c j (by norm_num)
theorem dig3_lt (c j : ℕ) : dig 3 c j < 3 := dig_lt 3 c j (by norm_num)

theorem prefixNnz_le (n : ℕ) (v : Fin n → ℤ) : prefixNnz v ≤ n := by
  unfold prefixNnz
  exact (Finset.card_le_univ _).trans (by simp)

/-- In the prefix case, the prefix weight of a decoded vector is its ternary weight. -/
theorem prefixNnz_hvec (n t0 tl b0 bl tc bc : ℕ) (h1 : t0 + tl ≤ n / 3) (h2 : n / 3 ≤ b0) :
    prefixNnz (hvec n t0 tl b0 bl tc bc) = tnz tl tc := by
  unfold prefixNnz tnz
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have e : ∀ i : Fin n, (if i.val < n / 3 ∧ hvec n t0 tl b0 bl tc bc i ≠ 0 then 1 else 0) =
      (if t0 ≤ i.val ∧ i.val < t0 + tl then nzd (dig 3 tc (i.val - t0)) else 0) := by
    intro i
    unfold hvec
    by_cases ht : t0 ≤ i.val ∧ i.val < t0 + tl
    · rw [if_pos ht, if_pos ht, nzd_eq (dig3_lt _ _)]
      have hv := val_ne_zero_iff (dig3_lt tc (i.val - t0))
      by_cases hz : dig 3 tc (i.val - t0) = 0
      · rw [if_pos hz, if_neg]; rw [hz] at hv ⊢; simp [val]
      · rw [if_neg hz, if_pos ⟨by omega, hv.mpr hz⟩]
    · rw [if_neg ht, if_neg ht]
      by_cases hb : b0 ≤ i.val ∧ i.val < b0 + bl
      · rw [if_pos hb, if_neg]; omega
      · rw [if_neg hb, if_neg]; simp
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  -- reindex the sum over `Fin n` to `range tl`
  rw [← Finset.sum_filter]
  have hn : t0 + tl ≤ n := le_trans h1 (Nat.div_le_self n 3)
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    have : tl = 0 := by omega
    subst this; simp
  refine Finset.sum_nbij' (fun i => i.val - t0) (fun j => ⟨(t0 + j) % n, Nat.mod_lt _ (by omega)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    ext; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro i hi; rfl

theorem mem_tcodes {tl w c : ℕ} : c ∈ tcodes tl w ↔ c < 3 ^ tl ∧ tnz tl c ≤ w := by
  simp [tcodes]

theorem tcodes_nodup (tl w : ℕ) : (tcodes tl w).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem helem_codes {tl bl w k : ℕ} (hk : k < hlen tl bl w) :
    (tcodes tl w).getD (k / 2 ^ bl) 0 ∈ tcodes tl w ∧ k % 2 ^ bl < 2 ^ bl ∧
      k / 2 ^ bl < (tcodes tl w).length := by
  have hp : 0 < 2 ^ bl := by positivity
  have h1 : k / 2 ^ bl < (tcodes tl w).length := by
    rw [Nat.div_lt_iff_lt_mul hp]; exact hk
  refine ⟨?_, Nat.mod_lt _ hp, h1⟩
  rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1

theorem hvec_mem_pi (n t0 tl b0 bl tc bc : ℕ) (i : Fin n) :
    hvec n t0 tl b0 bl tc bc i ∈ (if t0 ≤ i.val ∧ i.val < t0 + tl then ({-1, 0, 1} : Finset ℤ)
      else if b0 ≤ i.val ∧ i.val < b0 + bl then {0, 1} else {0}) := by
  unfold hvec
  split_ifs
  · have := dig3_lt tc (i.val - t0)
    unfold val; interval_cases (dig 3 tc (i.val - t0)) <;> simp
  · have := dig2_lt bc (i.val - b0)
    unfold val; interval_cases (dig 2 bc (i.val - b0)) <;> simp
  · simp

theorem helem_mem {n t0 tl b0 bl w k : ℕ} (hG : HGood n t0 tl b0 bl w) (hk : k < hlen tl bl w) :
    helem n t0 tl b0 bl w k ∈ HS n t0 tl b0 bl w := by
  obtain ⟨hc, -, -⟩ := helem_codes hk
  rw [mem_tcodes] at hc
  unfold HS helem
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => hvec_mem_pi n t0 tl b0 bl _ _ i, ?_⟩
  rcases hG.2.2.2 with ⟨h1, h2⟩ | ⟨_, h2⟩
  · rw [prefixNnz_hvec n t0 tl b0 bl _ _ h1 h2]; exact hc.2
  · exact (prefixNnz_le n _).trans h2

theorem hvec_inj {n t0 tl b0 bl w tc bc tc' bc' : ℕ} (hG : HGood n t0 tl b0 bl w)
    (htc : tc < 3 ^ tl) (htc' : tc' < 3 ^ tl) (hbc : bc < 2 ^ bl) (hbc' : bc' < 2 ^ bl)
    (h : hvec n t0 tl b0 bl tc bc = hvec n t0 tl b0 bl tc' bc') : tc = tc' ∧ bc = bc' := by
  obtain ⟨hdis, hn1, hn2, -⟩ := hG
  constructor
  · refine eq_of_dig_eq 3 (by norm_num) tl tc tc' htc htc' fun j hj => ?_
    have := congrFun h ⟨t0 + j, by omega⟩
    simp only [hvec, show t0 ≤ t0 + j ∧ t0 + j < t0 + tl from ⟨by omega, by omega⟩, if_true,
      Nat.add_sub_cancel_left] at this
    exact val_inj (dig3_lt _ _) (dig3_lt _ _) this
  · refine eq_of_dig_eq 2 (by norm_num) bl bc bc' hbc hbc' fun j hj => ?_
    have := congrFun h ⟨b0 + j, by omega⟩
    simp only [hvec, show ¬ (t0 ≤ b0 + j ∧ b0 + j < t0 + tl) by omega,
      show b0 ≤ b0 + j ∧ b0 + j < b0 + bl from ⟨by omega, by omega⟩, if_true, if_false,
      Nat.add_sub_cancel_left] at this
    exact val_inj (lt_trans (dig2_lt _ _) (by norm_num)) (lt_trans (dig2_lt _ _) (by norm_num)) this

theorem helem_inj {n t0 tl b0 bl w k k' : ℕ} (hG : HGood n t0 tl b0 bl w) (hk : k < hlen tl bl w)
    (hk' : k' < hlen tl bl w) (h : helem n t0 tl b0 bl w k = helem n t0 tl b0 bl w k') :
    k = k' := by
  obtain ⟨hc, hm, hl⟩ := helem_codes hk
  obtain ⟨hc', hm', hl'⟩ := helem_codes hk'
  rw [mem_tcodes] at hc hc'
  obtain ⟨e1, e2⟩ := hvec_inj hG hc.1 hc'.1 hm hm' h
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl'] at e1
  have e3 := (List.Nodup.getElem_inj_iff (tcodes_nodup tl w)).mp e1
  rw [← Nat.div_add_mod k (2 ^ bl), ← Nat.div_add_mod k' (2 ^ bl), e3, e2]

def code3 (x : ℤ) : ℕ := if x = -1 then 2 else if x = 1 then 1 else 0

theorem val_code3 {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) : val (code3 x) = x := by
  rcases hx with rfl | rfl | rfl <;> simp [code3, val]

theorem code3_lt (x : ℤ) : code3 x < 3 := by unfold code3; split_ifs <;> omega

theorem exists_helem {n t0 tl b0 bl w : ℕ} (hG : HGood n t0 tl b0 bl w) (v : Fin n → ℤ)
    (hv : v ∈ HS n t0 tl b0 bl w) : ∃ k < hlen tl bl w, helem n t0 tl b0 bl w k = v := by
  obtain ⟨hdis, hn1, hn2, hP⟩ := hG
  unfold HS at hv
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
  obtain ⟨hpi, hw⟩ := hv
  let g : ℕ → ℤ := fun i => if h : i < n then v ⟨i, h⟩ else 0
  obtain ⟨tc, htc, htcd⟩ := exists_of_digs 3 (by norm_num) tl (fun j => code3 (g (t0 + j)))
    (fun j => code3_lt _)
  obtain ⟨bc, hbc, hbcd⟩ := exists_of_digs 2 (by norm_num) bl
    (fun j => if g (b0 + j) = 1 then 1 else 0) (fun j => by split_ifs <;> omega)
  have hvec_eq : hvec n t0 tl b0 bl tc bc = v := by
    funext i
    have hi := hpi i
    have gi : g i.val = v i := by simp [g, i.isLt]
    unfold hvec
    by_cases ht : t0 ≤ i.val ∧ i.val < t0 + tl
    · rw [if_pos ht] at hi ⊢
      rw [htcd _ (by omega), show t0 + (i.val - t0) = i.val by omega, gi]
      apply val_code3; simpa using hi
    · rw [if_neg ht] at hi ⊢
      by_cases hb : b0 ≤ i.val ∧ i.val < b0 + bl
      · rw [if_pos hb] at hi ⊢
        rw [hbcd _ (by omega), show b0 + (i.val - b0) = i.val by omega, gi]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h <;> simp [h, val]
      · rw [if_neg hb] at hi ⊢
        simp at hi; exact hi.symm
  have htnz : tnz tl tc ≤ w := by
    rcases hP with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [← prefixNnz_hvec n t0 tl b0 bl tc bc h1 h2, hvec_eq]; exact hw
    · subst h1; simp [tnz]
  have hmem : tc ∈ tcodes tl w := mem_tcodes.mpr ⟨htc, htnz⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i * 2 ^ bl + bc, ?_, ?_⟩
  · unfold hlen
    have : i * 2 ^ bl + bc < (i + 1) * 2 ^ bl := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  · unfold helem
    have hp : 0 < 2 ^ bl := by positivity
    have e1 : (i * 2 ^ bl + bc) / 2 ^ bl = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hbc]; simp
    have e2 : (i * 2 ^ bl + bc) % 2 ^ bl = bc := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbc]
    rw [e1, e2, List.getD_eq_getElem _ _ hi, hget, hvec_eq]

theorem hlist_enum {n t0 tl b0 bl w : ℕ} (hG : HGood n t0 tl b0 bl w) :
    (hlist n t0 tl b0 bl w).Nodup ∧
      ∀ v, v ∈ hlist n t0 tl b0 bl w ↔ v ∈ HS n t0 tl b0 bl w := by
  refine ⟨List.Nodup.map_on (fun k hk k' hk' h => helem_inj hG (List.mem_range.mp hk)
    (List.mem_range.mp hk') h) List.nodup_range, fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact helem_mem hG (List.mem_range.mp hk)
  · intro hv
    obtain ⟨k, hk, rfl⟩ := exists_helem hG v hv
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Bucket joins of two index ranges -/

section Join
variable (N1 N2 : ℕ) (B1 bA bB : ℕ → ℕ) (two : Bool) (surv : ℕ → ℕ → Bool)

/-- The candidates for `k2`: the indices of the first list in bucket `bA k2`, then (if `two`)
those in bucket `bB k2`, each in increasing order. -/
def cand (k2 : ℕ) : List ℕ :=
  (List.range N1).filter (fun k1 => B1 k1 = bA k2) ++
    (if two then (List.range N1).filter (fun k1 => B1 k1 = bB k2) else [])

/-- The surviving pairs, in the order produced by the collection loop. -/
def pairs : List (ℕ × ℕ) :=
  (List.range N2).flatMap fun k2 =>
    ((cand N1 B1 bA bB two k2).filter (fun k1 => surv k1 k2)).map fun k1 => (k1, k2)

def inBk (k1 k2 : ℕ) : Prop := B1 k1 = bA k2 ∨ (two = true ∧ B1 k1 = bB k2)

theorem mem_cand {k1 k2 : ℕ} : k1 ∈ cand N1 B1 bA bB two k2 ↔ k1 < N1 ∧ inBk B1 bA bB two k1 k2 := by
  unfold cand inBk
  cases two <;> simp [List.mem_filter, List.mem_range] <;> tauto

theorem mem_pairs {k1 k2 : ℕ} : (k1, k2) ∈ pairs N1 N2 B1 bA bB two surv ↔
    k2 < N2 ∧ k1 < N1 ∧ inBk B1 bA bB two k1 k2 ∧ surv k1 k2 = true := by
  unfold pairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k2', hk2, k1', ⟨hc, hs⟩, rfl, rfl⟩
    exact ⟨hk2, ((mem_cand N1 B1 bA bB two).mp hc).1, ((mem_cand N1 B1 bA bB two).mp hc).2, hs⟩
  · rintro ⟨hk2, hk1, hb, hs⟩
    exact ⟨k2, hk2, k1, ⟨(mem_cand N1 B1 bA bB two).mpr ⟨hk1, hb⟩, hs⟩, rfl, rfl⟩

theorem cand_nodup (hAB : two = true → ∀ k2, bA k2 ≠ bB k2) (k2 : ℕ) :
    (cand N1 B1 bA bB two k2).Nodup := by
  unfold cand
  cases two
  · simpa using List.Nodup.filter _ List.nodup_range
  · simp only [if_true]
    refine List.Nodup.append (List.Nodup.filter _ List.nodup_range)
      (List.Nodup.filter _ List.nodup_range) ?_
    intro a ha hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hAB rfl k2 (ha.2.symm.trans hb.2)

theorem pairs_nodup (hAB : two = true → ∀ k2, bA k2 ≠ bB k2) :
    (pairs N1 N2 B1 bA bB two surv).Nodup := by
  unfold pairs
  refine List.nodup_flatMap.mpr ⟨fun k2 _ => ?_, ?_⟩
  · exact List.Nodup.map (fun a b h => (Prod.mk.inj h).1)
      (List.Nodup.filter _ (cand_nodup N1 B1 bA bB two hAB k2))
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b _ _ hab x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hab (Prod.mk.inj h).2.symm

/-- The number of scanned pairs, as computed from the bucket counts. -/
def scanCnt : ℕ :=
  ∑ k2 ∈ Finset.range N2, (((Finset.range N1).filter fun k1 => B1 k1 = bA k2).card +
    if two then ((Finset.range N1).filter fun k1 => B1 k1 = bB k2).card else 0)

open Classical in
theorem scanCnt_eq (hAB : two = true → ∀ k2, bA k2 ≠ bB k2) :
    scanCnt N1 N2 B1 bA bB two =
      ((Finset.range N1 ×ˢ Finset.range N2).filter fun p => inBk B1 bA bB two p.1 p.2).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  unfold scanCnt
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [← Finset.card_filter]
  unfold inBk
  cases two
  · simp
  · simp only [if_true, true_and]
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr fun k1 _ h1 h2 => hAB rfl k2 (h1.symm.trans h2)

end Join

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## The four half lists as `HS` instances, splitting along supports, and the bucket test -/

theorem pi_congr' {n : ℕ} {f g : Fin n → Finset ℤ} (h : ∀ i, f i = g i) :
    Fintype.piFinset f = Fintype.piFinset g := by
  rw [show f = g from funext h]

theorem leftHalf1_eq (n ℓ : ℕ) : leftHalf1 n ℓ = HS n 0 0 0 (leftMid n ℓ) n := by
  unfold leftHalf1 HS
  rw [Finset.filter_true_of_mem (fun v _ => prefixNnz_le n v)]
  exact pi_congr' fun i => by simp

theorem leftHalf2_eq (n ℓ : ℕ) (h : leftMid n ℓ ≤ n / 3 + ℓ) :
    leftHalf2 n ℓ = HS n 0 0 (leftMid n ℓ) (n / 3 + ℓ - leftMid n ℓ) n := by
  unfold leftHalf2 HS
  rw [Finset.filter_true_of_mem (fun v _ => prefixNnz_le n v)]
  refine pi_congr' fun i => ?_
  simp only [Nat.zero_le, true_and, zero_add, Nat.not_lt_zero, if_false]
  congr 1; apply propext; omega

theorem rightHalf1_eq (n ℓ w : ℕ) (h : n / 3 + ℓ ≤ rightMid n ℓ) :
    rightHalf1 n ℓ w = HS n 0 (n / 6) (n / 3 + ℓ) (rightMid n ℓ - (n / 3 + ℓ)) w := by
  unfold rightHalf1 HS
  congr 1
  refine pi_congr' fun i => ?_
  simp only [Nat.zero_le, true_and, zero_add]
  split_ifs <;> first | rfl | omega

theorem rightHalf2_eq (n ℓ w : ℕ) (h : rightMid n ℓ ≤ n) :
    rightHalf2 n ℓ w = HS n (n / 6) (n / 3 - n / 6) (rightMid n ℓ) (n - rightMid n ℓ) w := by
  unfold rightHalf2 HS
  congr 1
  refine pi_congr' fun i => ?_
  have := i.isLt
  split_ifs <;> first | rfl | omega

theorem good_left1 (n ℓ : ℕ) (h : n / 3 + ℓ ≤ n) : HGood n 0 0 0 (leftMid n ℓ) n := by
  unfold HGood leftMid; omega

theorem good_left2 (n ℓ : ℕ) (h : n / 3 + ℓ ≤ n) :
    HGood n 0 0 (leftMid n ℓ) (n / 3 + ℓ - leftMid n ℓ) n := by
  unfold HGood leftMid; omega

theorem good_right1 (n ℓ w : ℕ) (h : n / 3 + ℓ ≤ n) :
    HGood n 0 (n / 6) (n / 3 + ℓ) (rightMid n ℓ - (n / 3 + ℓ)) w := by
  unfold HGood rightMid; omega

theorem good_right2 (n ℓ w : ℕ) (h : n / 3 + ℓ ≤ n) :
    HGood n (n / 6) (n / 3 - n / 6) (rightMid n ℓ) (n - rightMid n ℓ) w := by
  unfold HGood rightMid; omega

/-! ### Splitting a vector along a set of coordinates -/

def restr {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if P i then a i else 0

theorem restr_add_restr {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a : Fin n → ℤ) :
    restr P a + restr (fun i => ¬ P i) a = a := by
  funext i; simp only [restr, Pi.add_apply]; split_ifs <;> simp

theorem restr_sum1 {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a1 a2 : Fin n → ℤ)
    (h1 : ∀ i, ¬ P i → a1 i = 0) (h2 : ∀ i, P i → a2 i = 0) : restr P (a1 + a2) = a1 := by
  funext i; simp only [restr, Pi.add_apply]; split_ifs with h
  · rw [h2 i h, add_zero]
  · rw [h1 i h]

theorem restr_sum2 {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a1 a2 : Fin n → ℤ)
    (h1 : ∀ i, ¬ P i → a1 i = 0) (h2 : ∀ i, P i → a2 i = 0) :
    restr (fun i => ¬ P i) (a1 + a2) = a2 := by
  funext i; simp only [restr, Pi.add_apply]
  by_cases h : P i
  · simp [h, h2 i h]
  · simp [h, h1 i h]

theorem dot_add' {n : ℕ} (a1 a2 z : Fin n → ℤ) : dot (a1 + a2) z = dot a1 z + dot a2 z := by
  unfold dot; rw [← Finset.sum_add_distrib]; congr 1; funext i; simp [add_mul]

/-! ### The bucket test -/

theorem mod_lt_two {a P : ℕ} (h : a < 2 * P) : a % P = if a < P then a else a - P := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- With `u₁, u₂ < P`, the bucket test of `Scanned` is membership in one of the two buckets
`(P - u₂) mod P` and `(2P - 1 - u₂) mod P`. -/
theorem bucket_iff (P u1 u2 : ℕ) (h1 : u1 < P) (h2 : u2 < P) :
    ((u1 + u2) % P = 0 ∨ (u1 + u2) % P = P - 1) ↔
      (u1 = (P - u2) % P ∨ u1 = (2 * P - 1 - u2) % P) := by
  rw [mod_lt_two (show u1 + u2 < 2 * P by omega), mod_lt_two (show P - u2 < 2 * P by omega),
    mod_lt_two (show 2 * P - 1 - u2 < 2 * P by omega)]
  split_ifs <;> omega

theorem scanned_nat (p q x1 x2 : ℕ) (hq : 0 < q) :
    Scanned p q (x1 : ℤ) (x2 : ℤ) ↔
      ((x1 / q + x2 / q) % (p / q) = 0 ∨ (x1 / q + x2 / q) % (p / q) = p / q - 1) := by
  unfold Scanned
  have e : ((x1 : ℤ) / (q : ℤ) + (x2 : ℤ) / (q : ℤ)) % ((p / q : ℕ) : ℤ) =
      (((x1 / q + x2 / q) % (p / q) : ℕ) : ℤ) := by push_cast; rfl
  rw [e]; omega

/-- Every surviving pair is scanned. -/
theorem survive_scanned (p q x1 x2 : ℕ) (hq : 0 < q) (hqp : q ∣ p) (h1 : x1 < p) (h2 : x2 < p)
    (hs : (x1 + x2) % p < q) :
    (x1 / q + x2 / q) % (p / q) = 0 ∨ (x1 / q + x2 / q) % (p / q) = p / q - 1 := by
  obtain ⟨P, rfl⟩ := hqp
  rw [Nat.mul_div_cancel_left _ hq]
  have hadd := Nat.add_div (a := x1) (b := x2) hq
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · subst h; omega
    · exact h
  have m1 := Nat.mod_le x1 q
  have m2 := Nat.mod_le x2 q
  by_cases hlt : x1 + x2 < q * P
  · rw [Nat.mod_eq_of_lt hlt] at hs
    have : (x1 + x2) / q = 0 := Nat.div_eq_of_lt hs
    left
    have : x1 / q + x2 / q = 0 := by split_ifs at hadd <;> omega
    rw [this, Nat.zero_mod]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
    have hd : (x1 + x2) / q = P :=
      Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_mul, one_mul, mul_comm]; omega)
    have hs2 : x1 / q + x2 / q = P ∨ x1 / q + x2 / q = P - 1 := by split_ifs at hadd <;> omega
    rcases hs2 with h | h
    · left; rw [h, Nat.mod_self]
    · right; rw [h, Nat.mod_eq_of_lt (by omega)]

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Lists as sums of two half lists, and the enumeration of the joined pairs -/

/-- A box `g` that is `f₁` on `P` and `f₂` off `P`, with `f₁ = {0}` off `P` and `f₂ = {0}` on
`P`, is the Minkowski sum of the boxes `f₁` and `f₂`. -/
theorem pi_split {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (f1 f2 g : Fin n → Finset ℤ)
    (h1 : ∀ i, ¬ P i → f1 i = {0}) (h2 : ∀ i, P i → f2 i = {0})
    (hg : ∀ i, g i = if P i then f1 i else f2 i) (z1 : ∀ i, (0 : ℤ) ∈ f1 i)
    (z2 : ∀ i, (0 : ℤ) ∈ f2 i) (v : Fin n → ℤ) :
    v ∈ Fintype.piFinset g ↔ ∃ a1 ∈ Fintype.piFinset f1, ∃ a2 ∈ Fintype.piFinset f2, v = a1 + a2 := by
  simp only [Fintype.mem_piFinset]
  constructor
  · intro hv
    refine ⟨restr P v, fun i => ?_, restr (fun i => ¬ P i) v, fun i => ?_,
      (restr_add_restr P v).symm⟩
    · have := hv i; rw [hg i] at this; unfold restr
      by_cases h : P i
      · rw [if_pos h] at this ⊢; exact this
      · rw [if_neg h]; exact z1 i
    · have := hv i; rw [hg i] at this; unfold restr
      by_cases h : P i
      · rw [if_neg (not_not.mpr h)]; exact z2 i
      · rw [if_neg h] at this; rw [if_pos h]; exact this
  · rintro ⟨a1, ha1, a2, ha2, rfl⟩ i
    rw [hg i]
    have x1 := ha1 i; have x2 := ha2 i
    by_cases h : P i
    · rw [if_pos h]; rw [h2 i h, Finset.mem_singleton] at x2; simpa [x2] using x1
    · rw [if_neg h]; rw [h1 i h, Finset.mem_singleton] at x1; simpa [x1] using x2

theorem supp_of_pi {n : ℕ} (P : Fin n → Prop) (f : Fin n → Finset ℤ) (h : ∀ i, P i → f i = {0})
    (a : Fin n → ℤ) (ha : a ∈ Fintype.piFinset f) (i : Fin n) (hi : P i) : a i = 0 := by
  have := (Fintype.mem_piFinset.mp ha) i; rwa [h i hi, Finset.mem_singleton] at this

theorem prefixNnz_add {n : ℕ} (a1 a2 : Fin n → ℤ) (h : ∀ i, a1 i = 0 ∨ a2 i = 0) :
    prefixNnz (a1 + a2) = prefixNnz a1 + prefixNnz a2 := by
  unfold prefixNnz
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
    rcases h i with h' | h' <;> simp [h']
  · rw [Finset.disjoint_filter]
    intro i _ ha hb
    rcases h i with h' | h'
    · exact ha.2 h'
    · exact hb.2 h'

/-- `leftList` is the sum of the two left half lists. -/
theorem leftList_split (n ℓ : ℕ) (v : Fin n → ℤ) :
    v ∈ leftList n ℓ ↔ ∃ a1 ∈ leftHalf1 n ℓ, ∃ a2 ∈ leftHalf2 n ℓ, v = a1 + a2 := by
  unfold leftList leftHalf1 leftHalf2
  refine pi_split (fun i : Fin n => i.val < leftMid n ℓ) _ _ _ (fun i h => by simp [h])
    (fun i h => by simp; omega) (fun i => ?_) (fun i => by split_ifs <;> simp)
    (fun i => by split_ifs <;> simp) v
  have : leftMid n ℓ ≤ n / 3 + ℓ := by unfold leftMid; omega
  split_ifs <;> first | rfl | omega

/-- `rightList` is the sum of the two right half lists, with `w` nonzero prefix entries in
total. -/
theorem rightList_split (n ℓ w : ℕ) (v : Fin n → ℤ) :
    v ∈ rightList n ℓ w ↔ ∃ b1 ∈ rightHalf1 n ℓ w, ∃ b2 ∈ rightHalf2 n ℓ w,
      v = b1 + b2 ∧ prefixNnz b1 + prefixNnz b2 = w := by
  have hm : n / 3 + ℓ ≤ rightMid n ℓ := by unfold rightMid; omega
  let P : Fin n → Prop := fun i => i.val < n / 6 ∨ (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ)
  let f1 : Fin n → Finset ℤ := fun i => if i.val < n / 6 then {-1, 0, 1}
    else if n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ then {0, 1} else {0}
  let f2 : Fin n → Finset ℤ := fun i => if n / 6 ≤ i.val ∧ i.val < n / 3 then {-1, 0, 1}
    else if rightMid n ℓ ≤ i.val then {0, 1} else {0}
  have h1 : ∀ i, ¬ P i → f1 i = {0} := fun i h => by
    simp only [P, not_or, not_and, not_lt] at h; simp only [f1]; split_ifs <;> first | rfl | omega
  have h2 : ∀ i, P i → f2 i = {0} := fun i h => by
    simp only [P] at h; simp only [f2]; split_ifs <;> first | rfl | omega
  have hsplit := pi_split P f1 f2 (fun i : Fin n =>
    if i.val < n / 3 then {-1, 0, 1} else if i.val < n / 3 + ℓ then {0} else {0, 1}) h1 h2
    (fun i => by simp only [P, f1, f2]; split_ifs <;> first | rfl | omega)
    (fun i => by simp only [f1]; split_ifs <;> simp) (fun i => by simp only [f2]; split_ifs <;> simp)
  have hdis : ∀ a1 ∈ Fintype.piFinset f1, ∀ a2 ∈ Fintype.piFinset f2, ∀ i, a1 i = 0 ∨ a2 i = 0 :=
    fun a1 ha1 a2 ha2 i => by
      by_cases h : P i
      · exact Or.inr (supp_of_pi P f2 h2 a2 ha2 i h)
      · exact Or.inl (supp_of_pi (fun i => ¬ P i) f1 h1 a1 ha1 i h)
  unfold rightList rightHalf1 rightHalf2
  rw [Finset.mem_filter, hsplit]
  constructor
  · rintro ⟨⟨a1, ha1, a2, ha2, rfl⟩, hw⟩
    have hw' : prefixNnz a1 + prefixNnz a2 = w := by
      rw [← prefixNnz_add a1 a2 (hdis a1 ha1 a2 ha2)]; exact hw
    exact ⟨a1, Finset.mem_filter.mpr ⟨ha1, by omega⟩, a2, Finset.mem_filter.mpr ⟨ha2, by omega⟩,
      rfl, hw'⟩
  · rintro ⟨a1, ha1, a2, ha2, rfl, hw⟩
    rw [Finset.mem_filter] at ha1 ha2
    refine ⟨⟨a1, ha1.1, a2, ha2.1, rfl⟩, ?_⟩
    show prefixNnz (a1 + a2) = w
    rw [prefixNnz_add a1 a2 (hdis a1 ha1.1 a2 ha2.1)]; exact hw

theorem leftHalf_disj (n ℓ : ℕ) (a1 a2 : Fin n → ℤ) (ha1 : a1 ∈ leftHalf1 n ℓ)
    (ha2 : a2 ∈ leftHalf2 n ℓ) :
    (∀ i, ¬ (i.val < leftMid n ℓ) → a1 i = 0) ∧ (∀ i, i.val < leftMid n ℓ → a2 i = 0) :=
  ⟨fun i h => supp_of_pi (fun i : Fin n => ¬ (i.val < leftMid n ℓ)) _ (fun i h => by simp [h])
      a1 ha1 i h,
    fun i h => supp_of_pi (fun i : Fin n => i.val < leftMid n ℓ) _ (fun i h => by simp; omega)
      a2 ha2 i h⟩

theorem rightHalf_disj (n ℓ w : ℕ) (b1 b2 : Fin n → ℤ) (hb1 : b1 ∈ rightHalf1 n ℓ w)
    (hb2 : b2 ∈ rightHalf2 n ℓ w) :
    (∀ i, ¬ (i.val < n / 6 ∨ (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ)) → b1 i = 0) ∧
      (∀ i, (i.val < n / 6 ∨ (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ)) → b2 i = 0) := by
  have hm : n / 3 + ℓ ≤ rightMid n ℓ := by unfold rightMid; omega
  unfold rightHalf1 at hb1; unfold rightHalf2 at hb2
  rw [Finset.mem_filter] at hb1 hb2
  refine ⟨fun i h => supp_of_pi (fun i : Fin n =>
      ¬ (i.val < n / 6 ∨ (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ))) _
      (fun i h => by simp only [not_or, not_and, not_lt] at h; split_ifs <;> first | rfl | omega)
      b1 hb1.1 i h,
    fun i h => supp_of_pi (fun i : Fin n =>
      (i.val < n / 6 ∨ (n / 3 + ℓ ≤ i.val ∧ i.val < rightMid n ℓ))) _
      (fun i h => by split_ifs <;> first | rfl | omega) b2 hb2.1 i h⟩

/-! ### Enumeration of the joined pairs -/

section EnumPairs
variable {n : ℕ} (N1 N2 : ℕ) (B1 bA bB : ℕ → ℕ) (two : Bool) (surv : ℕ → ℕ → Bool)
  (f1 f2 : ℕ → Fin n → ℤ) (S1 S2 : Finset (Fin n → ℤ)) (T : Set (Fin n → ℤ))
  (P : Fin n → Prop) [DecidablePred P]

theorem enum_pairs (hAB : two = true → ∀ k2, bA k2 ≠ bB k2)
    (hf1 : ((List.range N1).map f1).Nodup ∧ ∀ v, v ∈ (List.range N1).map f1 ↔ v ∈ S1)
    (hf2 : ((List.range N2).map f2).Nodup ∧ ∀ v, v ∈ (List.range N2).map f2 ↔ v ∈ S2)
    (hs1 : ∀ a ∈ S1, ∀ i, ¬ P i → a i = 0) (hs2 : ∀ a ∈ S2, ∀ i, P i → a i = 0)
    (Q : (Fin n → ℤ) → (Fin n → ℤ) → Prop)
    (hT : ∀ v, v ∈ T ↔ ∃ a1 ∈ S1, ∃ a2 ∈ S2, v = a1 + a2 ∧ Q a1 a2)
    (hsurv : ∀ k1 < N1, ∀ k2 < N2, (surv k1 k2 = true ↔ Q (f1 k1) (f2 k2)))
    (hin : ∀ k1 < N1, ∀ k2 < N2, Q (f1 k1) (f2 k2) → inBk B1 bA bB two k1 k2) :
    Enumerates ((pairs N1 N2 B1 bA bB two surv).map fun kk => f1 kk.1 + f2 kk.2) T := by
  have inj1 : ∀ k < N1, ∀ k' < N1, f1 k = f1 k' → k = k' := fun k hk k' hk' h =>
    (List.inj_on_of_nodup_map hf1.1) (List.mem_range.mpr hk) (List.mem_range.mpr hk') h
  have inj2 : ∀ k < N2, ∀ k' < N2, f2 k = f2 k' → k = k' := fun k hk k' hk' h =>
    (List.inj_on_of_nodup_map hf2.1) (List.mem_range.mpr hk) (List.mem_range.mpr hk') h
  have m1 : ∀ k < N1, f1 k ∈ S1 := fun k hk =>
    (hf1.2 _).mp (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  have m2 : ∀ k < N2, f2 k ∈ S2 := fun k hk =>
    (hf2.2 _).mp (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  refine ⟨List.Nodup.map_on ?_ (pairs_nodup N1 N2 B1 bA bB two surv hAB), fun v => ?_⟩
  · rintro ⟨k1, k2⟩ hk ⟨k1', k2'⟩ hk' h
    rw [mem_pairs] at hk hk'
    simp only at h
    have e1 := restr_sum1 P (f1 k1) (f2 k2) (hs1 _ (m1 k1 hk.2.1)) (hs2 _ (m2 k2 hk.1))
    have e1' := restr_sum1 P (f1 k1') (f2 k2') (hs1 _ (m1 k1' hk'.2.1)) (hs2 _ (m2 k2' hk'.1))
    have e2 := restr_sum2 P (f1 k1) (f2 k2) (hs1 _ (m1 k1 hk.2.1)) (hs2 _ (m2 k2 hk.1))
    have e2' := restr_sum2 P (f1 k1') (f2 k2') (hs1 _ (m1 k1' hk'.2.1)) (hs2 _ (m2 k2' hk'.1))
    rw [h] at e1 e2
    rw [inj1 k1 hk.2.1 k1' hk'.2.1 (e1.symm.trans e1'),
      inj2 k2 hk.1 k2' hk'.1 (e2.symm.trans e2')]
  · rw [hT, List.mem_map]
    constructor
    · rintro ⟨⟨k1, k2⟩, hk, rfl⟩
      rw [mem_pairs] at hk
      exact ⟨f1 k1, m1 k1 hk.2.1, f2 k2, m2 k2 hk.1, rfl,
        (hsurv k1 hk.2.1 k2 hk.1).mp hk.2.2.2⟩
    · rintro ⟨a1, ha1, a2, ha2, rfl, hQ⟩
      obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ((hf1.2 a1).mpr ha1)
      obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp ((hf2.2 a2).mpr ha2)
      rw [List.mem_range] at hk1 hk2
      exact ⟨(k1, k2), (mem_pairs _ _ _ _ _ _ _).mpr ⟨hk2, hk1, hin k1 hk1 k2 hk2 hQ,
        (hsurv k1 hk1 k2 hk2).mpr hQ⟩, rfl⟩

end EnumPairs

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Scan counts of the program versus `scanLeft` / `scanRight` -/

open Classical in
/-- Counting pairs of indices is counting pairs of the enumerated elements. -/
theorem card_filter_prod_bij {n : ℕ} (N1 N2 : ℕ) (f1 f2 : ℕ → Fin n → ℤ)
    (S1 S2 : Finset (Fin n → ℤ))
    (hf1 : ((List.range N1).map f1).Nodup ∧ ∀ v, v ∈ (List.range N1).map f1 ↔ v ∈ S1)
    (hf2 : ((List.range N2).map f2).Nodup ∧ ∀ v, v ∈ (List.range N2).map f2 ↔ v ∈ S2)
    (I : ℕ → ℕ → Prop) (R : (Fin n → ℤ) → (Fin n → ℤ) → Prop)
    (hIR : ∀ k1 < N1, ∀ k2 < N2, (I k1 k2 ↔ R (f1 k1) (f2 k2))) :
    ((Finset.range N1 ×ˢ Finset.range N2).filter fun p => I p.1 p.2).card =
      ((S1 ×ˢ S2).filter fun ab => R ab.1 ab.2).card := by
  have inj1 : ∀ k < N1, ∀ k' < N1, f1 k = f1 k' → k = k' := fun k hk k' hk' h =>
    (List.inj_on_of_nodup_map hf1.1) (List.mem_range.mpr hk) (List.mem_range.mpr hk') h
  have inj2 : ∀ k < N2, ∀ k' < N2, f2 k = f2 k' → k = k' := fun k hk k' hk' h =>
    (List.inj_on_of_nodup_map hf2.1) (List.mem_range.mpr hk) (List.mem_range.mpr hk') h
  refine Finset.card_bij (fun p _ => (f1 p.1, f2 p.2)) ?_ ?_ ?_
  · rintro ⟨k1, k2⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨(hf1.2 _).mp (List.mem_map.mpr ⟨k1, List.mem_range.mpr hp.1.1, rfl⟩),
      (hf2.2 _).mp (List.mem_map.mpr ⟨k2, List.mem_range.mpr hp.1.2, rfl⟩)⟩,
      (hIR k1 hp.1.1 k2 hp.1.2).mp hp.2⟩
  · rintro ⟨k1, k2⟩ hp ⟨k1', k2'⟩ hp' h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq] at hp hp' h
    rw [inj1 k1 hp.1.1 k1' hp'.1.1 h.1, inj2 k2 hp.1.2 k2' hp'.1.2 h.2]
  · rintro ⟨a1, a2⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ((hf1.2 a1).mpr hab.1.1)
    obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp ((hf2.2 a2).mpr hab.1.2)
    rw [List.mem_range] at hk1 hk2
    refine ⟨(k1, k2), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hk1, hk2⟩, (hIR k1 hk1 k2 hk2).mpr hab.2⟩

/-- The two buckets scanned for `u₂` are distinct when `P ≥ 2`. -/
theorem buckets_ne (P u2 : ℕ) (hP : 2 ≤ P) (h2 : u2 < P) : (P - u2) % P ≠ (2 * P - 1 - u2) % P := by
  rw [mod_lt_two (show P - u2 < 2 * P by omega), mod_lt_two (show 2 * P - 1 - u2 < 2 * P by omega)]
  split_ifs <;> omega

/-- Left bucket test: `inBk` with `B₁ = u₁`, `bA = (P - u₂) mod P`, `bB = (2P - 1 - u₂) mod P`
and `two = (2 ≤ P)` is exactly `Scanned`. -/
theorem left_inB_iff (p q x1 x2 : ℕ) (hq : 0 < q) (hqp : q ∣ p) (h1 : x1 < p) (h2 : x2 < p) :
    (x1 / q = (p / q - x2 / q) % (p / q) ∨
      (decide (2 ≤ p / q) = true ∧ x1 / q = (2 * (p / q) - 1 - x2 / q) % (p / q))) ↔
      Scanned p q (x1 : ℤ) (x2 : ℤ) := by
  obtain ⟨P, rfl⟩ := hqp
  rw [scanned_nat _ _ _ _ hq, Nat.mul_div_cancel_left _ hq]
  have u1 : x1 / q < P := Nat.div_lt_of_lt_mul h1
  have u2 : x2 / q < P := Nat.div_lt_of_lt_mul h2
  rw [bucket_iff P _ _ u1 u2]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hP2 : 2 ≤ P
      · exact Or.inr ⟨by simp [hP2], h⟩
      · left
        have : P = 1 := by omega
        subst this; simp at h ⊢; omega

/-- Right bucket test, with the group of the number of nonzero prefix entries: bucket
`g P + u` for an element with `g` nonzero prefix entries and residue bucket `u < P`. -/
theorem right_inB_iff (P g1 g2 w u1 u2 : ℕ) (hu1 : u1 < P) (hu2 : u2 < P) (hg2 : g2 ≤ w) :
    (g1 * P + u1 = (w - g2) * P + (P - u2) % P ∨
      (decide (2 ≤ P) = true ∧ g1 * P + u1 = (w - g2) * P + (2 * P - 1 - u2) % P)) ↔
      (g1 + g2 = w ∧ (u1 = (P - u2) % P ∨ (decide (2 ≤ P) = true ∧ u1 = (2 * P - 1 - u2) % P))) := by
  have hP : 0 < P := by omega
  have key : ∀ a b c d : ℕ, b < P → d < P → (a * P + b = c * P + d ↔ a = c ∧ b = d) := by
    intro a b c d hb hd
    constructor
    · intro h
      have e1 : (a * P + b) / P = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hb, zero_add]
      have e2 : (c * P + d) / P = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hd, zero_add]
      have hac : a = c := by rw [← e1, ← e2, h]
      subst hac; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [key _ _ _ _ hu1 (Nat.mod_lt _ hP), key _ _ _ _ hu1 (Nat.mod_lt _ hP)]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h0, h, h'⟩)
    · exact ⟨by omega, Or.inl h'⟩
    · exact ⟨by omega, Or.inr ⟨h0, h'⟩⟩
  · rintro ⟨h, h' | ⟨h0, h'⟩⟩
    · exact Or.inl ⟨by omega, h'⟩
    · exact Or.inr ⟨h0, by omega, h'⟩

/-- Residue of the hash key of a sum. -/
theorem hash_split (p : ℕ) (α β : ℤ) (d1 d2 : ℤ) :
    (α * (d1 + d2) + β) % (p : ℤ) = ((α * d1) % p + (α * d2 + β) % p) % p := by
  rw [← Int.add_emod]; ring_nf

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## `N_sum` as the number of distinct keys of the binary prefix codes -/

/-- The instance as a function on `ℕ` (zero beyond its length), as stored in a memory frame. -/
def zf {N : ℕ} (Z : Fin N → ℤ) (j : ℕ) : ℤ := if h : j < N then Z ⟨j, h⟩ else 0

/-- The key of the binary code `c` on the first `m` coordinates. -/
def keyOf (f : ℕ → ℤ) (m c : ℕ) : ℤ := ∑ j ∈ Finset.range m, val (dig 2 c j) * f j

theorem sum_prefix_eq {N m : ℕ} (hm : m ≤ N) (g : ℕ → ℤ) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin N => i.val < m), g i.val = ∑ j ∈ Finset.range m, g j := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < m then g j else 0) N,
    ← Finset.sum_filter]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem val_dig2 (c j : ℕ) : val (dig 2 c j) = if dig 2 c j = 1 then 1 else 0 := by
  have := dig_lt 2 c j (by norm_num)
  interval_cases h : dig 2 c j <;> simp [val]

theorem Nsum_codes {N : ℕ} (Z : Fin N → ℤ) :
    Nsum Z = ((Finset.range (2 ^ (N / 3))).image (keyOf (zf Z) (N / 3))).card := by
  unfold Nsum prefixSums
  congr 1
  have hm : N / 3 ≤ N := Nat.div_le_self _ _
  ext s
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_range]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨c, hc, hd⟩ := exists_of_digs 2 (by norm_num) (N / 3)
      (fun j => if h : j < N then (if (⟨j, h⟩ : Fin N) ∈ S then 1 else 0) else 0)
      (fun j => by split_ifs <;> norm_num)
    refine ⟨c, hc, ?_⟩
    have e1 : ∑ i ∈ S, Z i = ∑ i ∈ (Finset.univ.filter fun i : Fin N => i.val < N / 3),
        (if i ∈ S then Z i else 0) := by
      rw [← Finset.sum_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi; exact ⟨(Finset.mem_filter.mp (hS hi)).2, hi⟩
      · exact fun h => h.2
    rw [e1, keyOf]
    rw [← sum_prefix_eq hm (fun j => val (dig 2 c j) * zf Z j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i.val < N / 3 := (Finset.mem_filter.mp hi).2
    rw [hd i.val hi']
    simp only [zf, i.isLt, dif_pos, Fin.eta]
    split_ifs <;> simp [val]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(Finset.univ.filter fun i : Fin N => i.val < N / 3).filter
      (fun i => dig 2 c i.val = 1), Finset.filter_subset _ _, ?_⟩
    rw [Finset.sum_filter, keyOf, ← sum_prefix_eq hm (fun j => val (dig 2 c j) * zf Z j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_dig2]
    simp only [zf, i.isLt, dif_pos, Fin.eta]
    split_ifs <;> simp

end VM
end SubsetSumPartialMatch.SubsetSum


