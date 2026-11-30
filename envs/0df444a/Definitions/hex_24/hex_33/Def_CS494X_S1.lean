-- Prove2me | Definitions.hex_24.hex_33.Def_CS494X_S1
-- name    : CS494X_S1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:07.188055+00:00
-- url     : https://prove2.me/theorems/2433aa11-44e0-533a-933e-c343230b75e1
-- title:
--   Catalytic sorting machine library, part S1
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_8c.hex_b1.Def_CS494X_E1
import Definitions.hex_0c.hex_c9.Def_CS494X_N1
import Definitions.hex_8f.hex_e9.Def_CatalyticSorting494_Sorting_SortingInstance

section
set_option autoImplicit false
namespace CS494S.Sort
open CS494S.Cmp CatalyticSorting494.Sorting
def srank (g : ℕ) (k : ℕ → ℕ) (a : ℕ) : ℕ :=
  cnt g (fun c => decide (k c < k a)) + cnt a (fun c => decide (k c = k a))
theorem cnt_eq_sum (n : ℕ) (f : ℕ → Bool) : cnt n f = ∑ i ∈ Finset.range n, (f i).toNat := by
  induction n with
  | zero => simp [cnt]
  | succ n ih => rw [cnt_succ, ih, Finset.sum_range_succ]; cases f n <;> rfl
theorem cnt_le (n : ℕ) (f : ℕ → Bool) : cnt n f ≤ n := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem cnt_mono (n : ℕ) (f f' : ℕ → Bool) (h : ∀ i < n, f i = true → f' i = true) :
    cnt n f ≤ cnt n f' := by
  unfold cnt
  apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_range]
  exact fun ⟨hi, hf⟩ => ⟨hi, h i hi hf⟩
theorem cnt_mono_n (n m : ℕ) (f : ℕ → Bool) (h : n ≤ m) : cnt n f ≤ cnt m f := by
  unfold cnt
  apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_range]
  exact fun ⟨hi, hf⟩ => ⟨by omega, hf⟩
theorem cnt_congr (n : ℕ) (f f' : ℕ → Bool) (h : ∀ i < n, f i = f' i) : cnt n f = cnt n f' := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro i hi; rw [h i (Finset.mem_range.1 hi)]
theorem le_cnt_le (g : ℕ) (k : ℕ → ℕ) (a : ℕ) (ha : a < g) :
    srank g k a + 1 ≤ cnt g (fun c => decide (k c ≤ k a)) := by
  unfold srank
  have h1 : cnt g (fun c => decide (k c ≤ k a)) =
      cnt g (fun c => decide (k c < k a)) + cnt g (fun c => decide (k c = k a)) := by
    rw [cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rcases lt_trichotomy (k c) (k a) with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt, h.ne']
  have h2 : cnt a (fun c => decide (k c = k a)) + 1 ≤ cnt g (fun c => decide (k c = k a)) := by
    have := cnt_succ a (fun c => decide (k c = k a))
    simp only [decide_true, if_true] at this
    rw [← this]
    exact cnt_mono_n _ _ _ ha
  omega
theorem srank_lt (g : ℕ) (k : ℕ → ℕ) (a : ℕ) (ha : a < g) : srank g k a < g := by
  have := le_cnt_le g k a ha
  have := cnt_le g (fun c => decide (k c ≤ k a))
  omega
theorem srank_inj (g : ℕ) (k : ℕ → ℕ) (a a' : ℕ) (ha : a < g) (ha' : a' < g)
    (h : srank g k a = srank g k a') : a = a' := by
  have key : ∀ a a', a < g → a' < g → (k a < k a' ∨ (k a = k a' ∧ a < a')) →
      srank g k a < srank g k a' := by
    intro a a' ha ha' hlt
    rcases hlt with hlt | ⟨heq, hlt⟩
    · have h1 := le_cnt_le g k a ha
      have h2 : cnt g (fun c => decide (k c ≤ k a)) ≤ cnt g (fun c => decide (k c < k a')) :=
        cnt_mono _ _ _ (fun i _ hi => by simp at hi ⊢; omega)
      unfold srank at h1 ⊢; omega
    · unfold srank
      rw [heq]
      have h3 := cnt_succ a (fun c => decide (k c = k a'))
      rw [heq] at h3
      simp only [decide_true, if_true] at h3
      have h4 := cnt_mono_n (a + 1) a' (fun c => decide (k c = k a')) hlt
      omega
  by_contra hne
  rcases lt_trichotomy (k a) (k a') with h1 | h1 | h1
  · have := key a a' ha ha' (Or.inl h1); omega
  · rcases lt_or_gt_of_ne hne with h2 | h2
    · have := key a a' ha ha' (Or.inr ⟨h1, h2⟩); omega
    · have := key a' a ha' ha (Or.inr ⟨h1.symm, h2⟩); omega
  · have := key a' a ha' ha (Or.inl h1); omega
theorem srank_surj (g : ℕ) (k : ℕ → ℕ) (q : ℕ) (hq : q < g) : ∃ a, a < g ∧ srank g k a = q := by
  have himg : (Finset.range g).image (srank g k) = Finset.range g := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_image, Finset.mem_range] at hr ⊢
      obtain ⟨a, ha, rfl⟩ := hr
      exact srank_lt g k a ha
    · rw [Finset.card_image_of_injOn]
      intro a ha a' ha' h
      exact srank_inj g k a a' (Finset.mem_range.1 ha) (Finset.mem_range.1 ha') h
  have : q ∈ (Finset.range g).image (srank g k) := by rw [himg]; simpa using hq
  simp only [Finset.mem_image, Finset.mem_range] at this
  obtain ⟨a, ha, h⟩ := this
  exact ⟨a, ha, h⟩
theorem sorted_countP_lt (sl : List ℕ) (hs : sl.Pairwise (· ≤ ·)) (r : ℕ) (hr : r < sl.length) :
    sl.countP (fun e => decide (e < sl[r])) ≤ r := by
  have h0 : (sl.drop r).countP (fun e => decide (e < sl[r])) = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
    rw [List.getElem_drop]
    have hm' : r + m < sl.length := by simp at hm; omega
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have := (List.pairwise_iff_getElem.1 hs) r (r + m) hr hm' (by omega)
      simp; omega
  have h1 := List.countP_le_length (p := fun e => decide (e < sl[r])) (l := sl.take r)
  have h2 : sl.countP (fun e => decide (e < sl[r])) =
      (sl.take r).countP (fun e => decide (e < sl[r])) +
        (sl.drop r).countP (fun e => decide (e < sl[r])) := by
    rw [← List.countP_append, List.take_append_drop]
  rw [h2, h0]; simp at h1 ⊢; omega
theorem sorted_countP_le (sl : List ℕ) (hs : sl.Pairwise (· ≤ ·)) (r : ℕ) (hr : r < sl.length) :
    r + 1 ≤ sl.countP (fun e => decide (e ≤ sl[r])) := by
  have h1 : (sl.take (r + 1)).countP (fun e => decide (e ≤ sl[r])) = r + 1 := by
    rw [List.countP_eq_length.2]
    · simp; omega
    · intro e he
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
      rw [List.getElem_take]
      have hm' : m ≤ r := by simp at hm; omega
      rcases Nat.lt_or_ge m r with h | h
      · have := (List.pairwise_iff_getElem.1 hs) m r (by omega) hr h
        simpa using this
      · have : m = r := by omega
        subst this; simp
  rw [← h1]
  exact (List.take_sublist _ _).countP_le
theorem sorted_getD_srank (g : ℕ) (k : ℕ → ℕ) (a : ℕ) (ha : a < g) :
    ((List.ofFn (fun c : Fin g => k c)).insertionSort (· ≤ ·)).getD (srank g k a) 0 = k a := by
  set sl := (List.ofFn (fun c : Fin g => k c)).insertionSort (· ≤ ·) with hsl
  have hperm : sl.Perm (List.ofFn (fun c : Fin g => k c)) := List.perm_insertionSort _ _
  have hs : sl.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlen : sl.length = g := by rw [hperm.length_eq]; simp
  set r := srank g k a
  have hr : r < sl.length := by rw [hlen]; exact srank_lt g k a ha
  rw [List.getD_eq_getElem _ _ hr]
  have hc : ∀ p : ℕ → Bool, sl.countP p = cnt g (fun c => p (k c)) := by
    intro p; rw [hperm.countP_eq, cnt_ofFn]
  have hA := sorted_countP_lt sl hs r hr
  have hB := sorted_countP_le sl hs r hr
  rw [hc] at hA hB
  generalize sl[r] = u at hA hB ⊢
  have hv1 : cnt g (fun c => decide (k c < k a)) ≤ r := by
    show _ ≤ srank g k a; unfold srank; omega
  have hv2 := le_cnt_le g k a ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · 
    have : cnt g (fun c => decide (k c ≤ u)) ≤ cnt g (fun c => decide (k c < k a)) :=
      cnt_mono _ _ _ (fun i _ hi => by simp at hi ⊢; omega)
    omega
  · have : cnt g (fun c => decide (k c ≤ k a)) ≤ cnt g (fun c => decide (k c < u)) :=
      cnt_mono _ _ _ (fun i _ hi => by simp at hi ⊢; omega)
    omega
theorem bxs_srank (g : ℕ) (k : ℕ → ℕ) (q t : ℕ) (hq : q < g) :
    bxs g (fun a => decide (srank g k a = q) && (k a).testBit t) =
      (((List.ofFn (fun c : Fin g => k c)).insertionSort (· ≤ ·)).getD q 0).testBit t := by
  obtain ⟨a0, ha0, hr0⟩ := srank_surj g k q hq
  rw [bxs_single g a0 _ ha0]
  · rw [← hr0, sorted_getD_srank g k a0 ha0]; simp
  · intro a ha hne
    have : srank g k a ≠ q := fun h => hne (srank_inj g k a a0 ha ha0 (h.trans hr0.symm))
    simp [this]
theorem natBits_length (b v : ℕ) : (natBits b v).length = b := by simp [natBits]
theorem flatMap_natBits_length (b : ℕ) (L : List ℕ) : (L.flatMap (natBits b)).length = L.length * b := by
  induction L with
  | nil => simp
  | cons h t ih => rw [List.flatMap_cons, List.length_append, ih, natBits_length]; simp; ring
theorem flatMap_natBits_getD (b : ℕ) (L : List ℕ) (p t : ℕ) (hp : p < L.length) (ht : t < b) :
    (L.flatMap (natBits b)).getD (p * b + t) false = (L.getD p 0).testBit t := by
  induction L generalizing p with
  | nil => simp at hp
  | cons h l ih =>
    rw [List.flatMap_cons]
    rcases p with _ | p
    · rw [List.getD_append _ _ _ _ (by rw [natBits_length]; omega)]
      simp [natBits, List.getD_eq_getElem?_getD, ht]
    · rw [List.getD_append_right _ _ _ _ (by rw [natBits_length]; nlinarith)]
      rw [natBits_length, show (p + 1) * b + t - b = p * b + t by rw [add_mul]; omega]
      rw [ih p (by simpa using hp)]
      simp
theorem sorted_pad (n N b : ℕ) (keys : List ℕ) (hlen : keys.length = n)
    (hk : ∀ v ∈ keys, v < 2 ^ b) (hN : n ≤ N) (p : ℕ) (hp : p < n) :
    ((List.ofFn (fun i : Fin N => if (i : ℕ) < n then keys.getD i 0 else 2 ^ b)).insertionSort
        (· ≤ ·)).getD p 0 = (keys.insertionSort (· ≤ ·)).getD p 0 := by
  have hof : List.ofFn (fun i : Fin N => if (i : ℕ) < n then keys.getD i 0 else 2 ^ b) =
      keys ++ List.replicate (N - n) (2 ^ b) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      rw [List.getElem_append]
      split_ifs with h3 h4 h4
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ h3 : i < keys.length)]
      · omega
      · omega
      · simp
  rw [hof]
  have heq : (keys ++ List.replicate (N - n) (2 ^ b)).insertionSort (· ≤ ·) =
      keys.insertionSort (· ≤ ·) ++ List.replicate (N - n) (2 ^ b) := by
    apply List.Perm.eq_of_pairwise' (r := fun a b : ℕ => a ≤ b)
    · exact List.pairwise_insertionSort _ _
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_insertionSort _ _, ?_, ?_⟩
      · rw [List.pairwise_replicate]; right; exact le_refl _
      · intro a ha c hc
        rw [List.eq_of_mem_replicate hc]
        exact (hk a ((List.perm_insertionSort _ _).subset ha)).le
    · exact (List.perm_insertionSort _ _).trans
        ((List.perm_insertionSort _ _).symm.append_right _)
  rw [heq, List.getD_append]
  rw [List.length_insertionSort, hlen]; exact hp
end CS494S.Sort
end

section
set_option autoImplicit false
namespace CS494S.Sort
open CatalyticSorting494.Sorting
structure Prm where
  n : ℕ
  b : ℕ
  W : ℕ
  c0 : ℕ
  K : ℕ
  lq : ℕ
  lx : ℕ
structure Gt where
  fanin : ℕ
  src : ℕ → ℕ
  sel : ℕ → Sel
  md : ℕ
  ex : ℕ
  pol : Bool
def copyG (j : ℕ) : Gt := ⟨1, fun _ => j, fun _ => .al, 2, 1, false⟩
def xorG (n : ℕ) (f : ℕ → ℕ) : Gt := ⟨n, f, fun _ => .al, 2, 1, false⟩
def norG (n md : ℕ) (f : ℕ → ℕ) : Gt := ⟨n, f, fun _ => .al, md, 0, false⟩
def orG (n md : ℕ) (f : ℕ → ℕ) : Gt := ⟨n, f, fun _ => .al, md, 0, true⟩
def orSumG (md j : ℕ) : Gt := ⟨1, fun _ => j, fun _ => .sum, md, 0, true⟩
def andG (j1 j2 : ℕ) : Gt := ⟨2, fun k => if k = 0 then j1 else j2, fun _ => .al, 4, 2, false⟩
def laneG (j t : ℕ) : Gt := ⟨1, fun _ => j, fun _ => .lane t, 2, 1, false⟩
def exactG (n md q : ℕ) (f : ℕ → ℕ) : Gt := ⟨n, f, fun _ => .al, md, q, false⟩
def isVec (kd : ℕ) : Bool :=
  kd == 0 || kd == 1 || kd == 8 || kd == 9 || kd == 11 || kd == 12 || kd == 15 || kd == 16 ||
    kd == 17 || kd == 18 || kd == 26
def stg : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 6 | 9 => 6
  | 10 => 7 | 11 => 7 | 12 => 7 | 13 => 8 | 14 => 9 | 15 => 10 | 16 => 10 | 17 => 11 | 18 => 11
  | 19 => 12 | 20 => 12 | 21 => 13 | 22 => 14 | 23 => 15 | 24 => 16 | 25 => 17 | 26 => 18
  | _ => 0
def lst : ℕ → ℕ
  | 0 => 17 | 1 => 5 | 2 => 5 | 3 => 4 | 4 => 4 | 5 => 16 | 6 => 5 | 7 => 6 | 8 => 6 | 9 => 6
  | 10 => 8 | 11 => 9 | 12 => 9 | 13 => 8 | 14 => 9 | 15 => 10 | 16 => 10 | 17 => 11 | 18 => 11
  | 19 => 14 | 20 => 13 | 21 => 13 | 22 => 14 | 23 => 15 | 24 => 16 | 25 => 17 | 26 => 18
  | _ => 0
namespace Prm
variable (p : Prm)
def g : ℕ := 2 ^ p.c0
def Q : ℕ := 2 ^ p.lq
def P : ℕ := p.Q * p.Q
def X : ℕ := 2 ^ p.lx
def lN : ℕ := Net.cs p.c0 p.K
def N : ℕ := 2 ^ p.lN
def NGr : ℕ := 2 ^ (p.lN - p.c0)
def MW : ℕ := 2 ^ (Nat.log 2 p.W + 1)
def depth : ℕ := 19 * 4 ^ p.K + 1
def sz : ℕ := p.NGr * (32 * p.g * p.g * p.X)
def enc (G kd a b x : ℕ) : ℕ := (((G * 32 + kd) * p.g + a) * p.g + b) * p.X + x
def xOf (i : ℕ) : ℕ := i % p.X
def bOf (i : ℕ) : ℕ := i / p.X % p.g
def aOf (i : ℕ) : ℕ := i / p.X / p.g % p.g
def kOf (i : ℕ) : ℕ := i / p.X / p.g / p.g % 32
def GOf (i : ℕ) : ℕ := i / p.X / p.g / p.g / 32
def kpos (r w : ℕ) : ℕ := p.enc (r / p.g) 0 (r % p.g) 0 w
def validB (kd b x : ℕ) : Bool :=
  match kd with
  | 0 => b == 0 && decide (x < p.P)
  | 1 | 2 | 7 | 8 | 9 | 26 => decide (x < p.P)
  | 3 | 4 | 6 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide (x < p.Q)
  | 5 | 17 | 18 | 24 | 25 => x == 0
  | 19 | 20 | 21 | 22 | 23 => decide (x < p.W)
  | _ => false
def compGate (j t kd G a b x : ℕ) : Gt :=
  let e := fun kd' a' b' x' => p.enc G kd' a' b' x'
  let ka := p.kpos (Net.wire p.c0 p.K j (G * p.g + a)) x
  let kb := p.kpos (Net.wire p.c0 p.K j (G * p.g + b)) x
  match kd with
  | 0 => if t = 1 then copyG ka else xorG p.g (fun k => e 26 k a x)
  | 1 => xorG 2 (fun k => if k = 0 then ka else kb)
  | 2 => orSumG p.MW (e 1 a b x)
  | 3 => orG p.Q (2 * p.Q) (fun k => e 2 a b (x * p.Q + k))
  | 4 => norG (p.Q - 1 - x) (2 * p.Q) (fun k => e 3 a b (x + 1 + k))
  | 5 => norG p.Q (2 * p.Q) (fun k => e 3 a b k)
  | 6 => andG (e 3 a b x) (e 4 a b x)
  | 7 => andG (e 6 a b (x / p.Q)) (e 2 a b x)
  | 8 => andG (e 6 a b (x / p.Q)) (e 0 a 0 x)
  | 9 => andG (e 6 a b (x / p.Q)) (e 1 a b x)
  | 10 => xorG p.Q (fun k => e 7 a b (k * p.Q + x))
  | 11 => xorG p.Q (fun k => e 8 a b (k * p.Q + x))
  | 12 => xorG p.Q (fun k => e 9 a b (k * p.Q + x))
  | 13 => norG (p.Q - 1 - x) (2 * p.Q) (fun k => e 10 a b (x + 1 + k))
  | 14 => andG (e 10 a b x) (e 13 a b x)
  | 15 => andG (e 14 a b x) (e 11 a b x)
  | 16 => andG (e 14 a b x) (e 12 a b x)
  | 17 => xorG p.Q (fun k => e 15 a b k)
  | 18 => xorG p.Q (fun k => e 16 a b k)
  | 19 => laneG (e 17 a b 0) x
  | 20 => laneG (e 18 a b 0) x
  | 21 => norG (p.W - 1 - x) p.MW (fun k => e 20 a b (x + 1 + k))
  | 22 => andG (e 20 a b x) (e 21 a b x)
  | 23 => andG (e 22 a b x) (e 19 a b x)
  | 24 => xorG p.W (fun k => e 23 a b k)
  | 25 => exactG (p.g + a) (2 * p.g) b (fun k => if k < p.g then e 24 a k 0 else e 5 a (k - p.g) 0)
  | 26 => andG (e 25 a b 0) (e 0 a 0 x)
  | _ => copyG (e kd a b x)
def isComp (t kd : ℕ) : Bool := t == stg kd || (kd == 0 && t == 19)
def gate (ℓ i : ℕ) : Gt :=
  if ℓ = 0 then copyG i
  else if ℓ ≤ 19 * 4 ^ p.K then
    if isComp ((ℓ - 1) % 19 + 1) (p.kOf i) && p.validB (p.kOf i) (p.bOf i) (p.xOf i) then
      p.compGate ((ℓ - 1) / 19) ((ℓ - 1) % 19 + 1) (p.kOf i) (p.GOf i) (p.aOf i) (p.bOf i) (p.xOf i)
    else copyG i
  else if p.kOf i = 0 ∧ p.validB 0 (p.bOf i) (p.xOf i) = true then
    copyG (p.kpos (Net.fout p.c0 p.K (p.GOf i * p.g + p.aOf i)) (p.xOf i))
  else copyG i
def vc : VC where
  F := p.W
  depth := p.depth
  size := fun _ => p.sz
  vec := fun _ i => isVec (p.kOf i)
  fanin := fun ℓ i => (p.gate ℓ i).fanin
  src := fun ℓ i k => (p.gate ℓ i).src k
  sel := fun ℓ i k => (p.gate ℓ i).sel k
  md := fun ℓ i => (p.gate ℓ i).md
  ex := fun ℓ i => (p.gate ℓ i).ex
  pol := fun ℓ i => (p.gate ℓ i).pol
def ext (keys : List ℕ) (r : ℕ) : ℕ := if r < p.n then keys.getD r 0 else 2 ^ p.b
def pos (i : ℕ) : ℕ := p.GOf i * p.g + p.aOf i
def iv (keys : List ℕ) (i s : ℕ) : Bool :=
  (p.kOf i == 0 && p.bOf i == 0 && decide (p.xOf i < p.P)) &&
    (p.ext keys (p.pos i)).testBit (p.xOf i * p.W + s)
def om : OutMap where
  act := fun i => p.kOf i == 0 && p.bOf i == 0 && decide (p.xOf i < p.P) && decide (p.pos i < p.n) &&
    decide (p.xOf i * p.W < p.b)
  a := fun i => p.pos i * p.b + p.xOf i * p.W
  lo := fun _ => 0
  hi := fun i => min p.W (p.b - p.xOf i * p.W)
def eMax : ℕ := max (max 2 (p.lq + 1)) (max (p.c0 + 1) (Nat.log 2 p.W + 1))
def kap : ℕ := max 2 (Nat.log 2 p.W + 1)
def LS : ℕ := p.lN + p.c0 + 5 + p.lx
def E : ℕ := 8 * p.sz + 64 * p.N * p.g * (p.Q * p.Q + p.W * p.W + 4 * p.g)
def bigF (kd : ℕ) : ℕ :=
  match kd with
  | 0 => p.g
  | 3 | 4 | 5 | 10 | 11 | 12 | 13 | 17 | 18 => p.Q
  | 21 | 24 => p.W
  | 25 => 2 * p.g
  | _ => 0
structure Ok : Prop where
  n_pos : 0 < p.n
  n_le : p.n ≤ p.N
  c0_ge : 4 ≤ p.c0
  c0_le : p.c0 ≤ p.lN
  bits : p.b + 1 ≤ p.P * p.W
  W_ge : 4 ≤ p.W
  P_le : p.P ≤ p.X
  W_le : p.W ≤ p.X
  eMax_le : p.eMax ≤ p.W
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
namespace CS494S.Sort
open CatalyticSorting494.Sorting
theorem dm (u v x : ℕ) (hx : x < v) : (u * v + x) / v = u ∧ (u * v + x) % v = x := by
  have hv : 0 < v := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt hx, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
theorem lt_mul_succ (u v x : ℕ) (hx : x < v) : u * v + x < (u + 1) * v := by
  rw [add_mul, one_mul]; omega
namespace Prm
variable (p : Prm)
theorem g_pos : 0 < p.g := Nat.pow_pos (by norm_num)
theorem Q_pos : 0 < p.Q := Nat.pow_pos (by norm_num)
theorem X_pos : 0 < p.X := Nat.pow_pos (by norm_num)
theorem NGr_pos : 0 < p.NGr := Nat.pow_pos (by norm_num)
theorem P_pos : 0 < p.P := Nat.mul_pos p.Q_pos p.Q_pos
theorem Q_le_P : p.Q ≤ p.P := Nat.le_mul_of_pos_right _ p.Q_pos
theorem N_eq (hc : p.c0 ≤ p.lN) : p.N = p.NGr * p.g := by
  unfold N NGr g; rw [← pow_add]; congr 1; omega
theorem xOf_enc (G kd a b x : ℕ) (hx : x < p.X) : p.xOf (p.enc G kd a b x) = x :=
  (dm _ _ _ hx).2
theorem bOf_enc (G kd a b x : ℕ) (hb : b < p.g) (hx : x < p.X) : p.bOf (p.enc G kd a b x) = b := by
  unfold bOf enc; rw [(dm _ _ _ hx).1, (dm _ _ _ hb).2]
theorem aOf_enc (G kd a b x : ℕ) (ha : a < p.g) (hb : b < p.g) (hx : x < p.X) :
    p.aOf (p.enc G kd a b x) = a := by
  unfold aOf enc; rw [(dm _ _ _ hx).1, (dm _ _ _ hb).1, (dm _ _ _ ha).2]
theorem kOf_enc (G kd a b x : ℕ) (hk : kd < 32) (ha : a < p.g) (hb : b < p.g) (hx : x < p.X) :
    p.kOf (p.enc G kd a b x) = kd := by
  unfold kOf enc; rw [(dm _ _ _ hx).1, (dm _ _ _ hb).1, (dm _ _ _ ha).1, (dm _ _ _ hk).2]
theorem GOf_enc (G kd a b x : ℕ) (hk : kd < 32) (ha : a < p.g) (hb : b < p.g) (hx : x < p.X) :
    p.GOf (p.enc G kd a b x) = G := by
  unfold GOf enc; rw [(dm _ _ _ hx).1, (dm _ _ _ hb).1, (dm _ _ _ ha).1, (dm _ _ _ hk).1]
theorem enc_dec (i : ℕ) : p.enc (p.GOf i) (p.kOf i) (p.aOf i) (p.bOf i) (p.xOf i) = i := by
  unfold enc GOf kOf aOf bOf xOf
  rw [Nat.div_add_mod' (i / p.X / p.g / p.g) 32, Nat.div_add_mod' (i / p.X / p.g) p.g,
    Nat.div_add_mod' (i / p.X) p.g, Nat.div_add_mod' i p.X]
theorem enc_inj (G kd a b x G' kd' a' b' x' : ℕ) (hk : kd < 32) (ha : a < p.g) (hb : b < p.g)
    (hx : x < p.X) (hk' : kd' < 32) (ha' : a' < p.g) (hb' : b' < p.g) (hx' : x' < p.X)
    (h : p.enc G kd a b x = p.enc G' kd' a' b' x') :
    G = G' ∧ kd = kd' ∧ a = a' ∧ b = b' ∧ x = x' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← p.GOf_enc G kd a b x hk ha hb hx, h, p.GOf_enc _ _ _ _ _ hk' ha' hb' hx']
  · rw [← p.kOf_enc G kd a b x hk ha hb hx, h, p.kOf_enc _ _ _ _ _ hk' ha' hb' hx']
  · rw [← p.aOf_enc G kd a b x ha hb hx, h, p.aOf_enc _ _ _ _ _ ha' hb' hx']
  · rw [← p.bOf_enc G kd a b x hb hx, h, p.bOf_enc _ _ _ _ _ hb' hx']
  · rw [← p.xOf_enc G kd a b x hx, h, p.xOf_enc _ _ _ _ _ hx']
theorem enc_lt (G kd a b x : ℕ) (hG : G < p.NGr) (hk : kd < 32) (ha : a < p.g) (hb : b < p.g)
    (hx : x < p.X) : p.enc G kd a b x < p.sz := by
  unfold enc sz
  have h1 := lt_mul_succ (((G * 32 + kd) * p.g + a) * p.g + b) p.X x hx
  have h2 : ((G * 32 + kd) * p.g + a) * p.g + b + 1 ≤ ((G * 32 + kd) * p.g + a + 1) * p.g :=
    lt_mul_succ _ _ _ hb
  have h3 : (G * 32 + kd) * p.g + a + 1 ≤ (G * 32 + kd + 1) * p.g := lt_mul_succ _ _ _ ha
  have h4 : G * 32 + kd + 1 ≤ (G + 1) * 32 := by omega
  have h5 : G + 1 ≤ p.NGr := hG
  have hX := p.X_pos
  have hg := p.g_pos
  calc _ < (((G * 32 + kd) * p.g + a) * p.g + b + 1) * p.X := h1
    _ ≤ ((G * 32 + kd) * p.g + a + 1) * p.g * p.X := Nat.mul_le_mul_right _ h2
    _ ≤ (G * 32 + kd + 1) * p.g * p.g * p.X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
    _ ≤ (G + 1) * 32 * p.g * p.g * p.X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))
    _ ≤ p.NGr * 32 * p.g * p.g * p.X := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h5
    _ = p.NGr * (32 * p.g * p.g * p.X) := by ring
theorem GOf_lt (i : ℕ) (hi : i < p.sz) : p.GOf i < p.NGr := by
  unfold GOf sz at *
  have hX := p.X_pos
  have hg := p.g_pos
  rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.div_lt_iff_lt_mul hg, Nat.div_lt_iff_lt_mul hg,
    Nat.div_lt_iff_lt_mul hX]
  calc i < p.NGr * (32 * p.g * p.g * p.X) := hi
    _ = p.NGr * 32 * p.g * p.g * p.X := by ring
theorem kOf_lt (i : ℕ) : p.kOf i < 32 := Nat.mod_lt _ (by norm_num)
theorem aOf_lt (i : ℕ) : p.aOf i < p.g := Nat.mod_lt _ p.g_pos
theorem bOf_lt (i : ℕ) : p.bOf i < p.g := Nat.mod_lt _ p.g_pos
theorem xOf_lt (i : ℕ) : p.xOf i < p.X := Nat.mod_lt _ p.X_pos
theorem sz_eq (hc : p.c0 ≤ p.lN) : p.sz = 2 ^ p.LS := by
  unfold sz LS NGr g X
  have : p.lN + p.c0 + 5 + p.lx = (p.lN - p.c0) + 5 + p.c0 + p.c0 + p.lx := by omega
  rw [this, pow_add, pow_add, pow_add, pow_add]; norm_num; ring
theorem pos_lt (G a : ℕ) (hc : p.c0 ≤ p.lN) (hG : G < p.NGr) (ha : a < p.g) : G * p.g + a < p.N := by
  rw [p.N_eq hc]
  calc G * p.g + a < (G + 1) * p.g := lt_mul_succ _ _ _ ha
    _ ≤ p.NGr * p.g := Nat.mul_le_mul_right _ hG
theorem kpos_lt (r w : ℕ) (hc : p.c0 ≤ p.lN) (hr : r < p.N) (hw : w < p.X) : p.kpos r w < p.sz := by
  unfold kpos
  apply p.enc_lt _ _ _ _ _ _ (by norm_num) (Nat.mod_lt _ p.g_pos) p.g_pos hw
  rw [p.N_eq hc] at hr
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
theorem kpos_eq (r w : ℕ) : p.kpos r w = p.enc (r / p.g) 0 (r % p.g) 0 w := rfl
theorem gate_comp (j t kd G a b x : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ 19) (hj : j < 4 ^ p.K)
    (hk : kd < 32) (ha : a < p.g) (hb : b < p.g) (hx : x < p.X)
    (hc : isComp t kd = true) (hv : p.validB kd b x = true) :
    p.gate (19 * j + t) (p.enc G kd a b x) = p.compGate j t kd G a b x := by
  unfold gate
  rw [if_neg (by omega), if_pos (by omega)]
  have e1 : (19 * j + t - 1) / 19 = j := by omega
  have e2 : (19 * j + t - 1) % 19 + 1 = t := by omega
  rw [e1, e2, p.kOf_enc _ _ _ _ _ hk ha hb hx, p.bOf_enc _ _ _ _ _ hb hx, p.xOf_enc _ _ _ _ _ hx,
    p.GOf_enc _ _ _ _ _ hk ha hb hx, p.aOf_enc _ _ _ _ _ ha hb hx, hc, hv]
  rfl
theorem gate_copy (j t i : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ 19) (hj : j < 4 ^ p.K)
    (hc : (isComp t (p.kOf i) && p.validB (p.kOf i) (p.bOf i) (p.xOf i)) = false) :
    p.gate (19 * j + t) i = copyG i := by
  unfold gate
  rw [if_neg (by omega), if_pos (by omega)]
  have e2 : (19 * j + t - 1) % 19 + 1 = t := by omega
  rw [e2, hc]
  rfl
theorem gate_route (G a x : ℕ) (ha : a < p.g) (hx : x < p.P) (hPX : p.P ≤ p.X) :
    p.gate p.depth (p.enc G 0 a 0 x) =
      copyG (p.kpos (Net.fout p.c0 p.K (G * p.g + a)) x) := by
  unfold gate depth
  have hxX : x < p.X := lt_of_lt_of_le hx hPX
  rw [if_neg (by omega), if_neg (by omega), if_pos]
  · rw [p.GOf_enc _ _ _ _ _ (by norm_num) ha p.g_pos hxX, p.aOf_enc _ _ _ _ _ ha p.g_pos hxX,
      p.xOf_enc _ _ _ _ _ hxX]
  · rw [p.kOf_enc _ _ _ _ _ (by norm_num) ha p.g_pos hxX, p.bOf_enc _ _ _ _ _ p.g_pos hxX,
      p.xOf_enc _ _ _ _ _ hxX]
    simp [validB, hx]
theorem gate_route_copy (i : ℕ) (h : ¬ (p.kOf i = 0 ∧ p.validB 0 (p.bOf i) (p.xOf i) = true)) :
    p.gate p.depth i = copyG i := by
  unfold gate depth
  rw [if_neg (by omega), if_neg (by omega), if_neg h]
theorem gate_zero (i : ℕ) : p.gate 0 i = copyG i := by unfold gate; simp
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace CS494S.Sort
open CatalyticSorting494.Sorting
namespace Prm
variable (p : Prm)
def GOK (gt : Gt) (vg : Bool) : Prop :=
  0 < gt.md ∧ gt.ex < gt.md ∧ ∀ k < gt.fanin, gt.src k < p.sz ∧
    match gt.sel k with
    | .al => isVec (p.kOf (gt.src k)) = true → vg = true
    | .sum => True
    | .lane t => isVec (p.kOf (gt.src k)) = true ∧ t < p.W
def GB (gt : Gt) (vg : Bool) : Prop :=
  gt.fanin ≤ 2 * p.g + p.Q + p.W ∧ (vg = true → gt.md ≤ 4) ∧ ∃ e, e ≤ p.eMax ∧ gt.md = 2 ^ e
theorem eMax_ge : 2 ≤ p.eMax ∧ p.lq + 1 ≤ p.eMax ∧ p.c0 + 1 ≤ p.eMax ∧ Nat.log 2 p.W + 1 ≤ p.eMax := by
  unfold eMax; omega
theorem two_Q : 2 * p.Q = 2 ^ (p.lq + 1) := by unfold Q; rw [pow_succ]; ring
theorem two_g : 2 * p.g = 2 ^ (p.c0 + 1) := by unfold g; rw [pow_succ]; ring
theorem copy_ok (i : ℕ) (hi : i < p.sz) : p.GOK (copyG i) (isVec (p.kOf i)) ∧
    p.GB (copyG i) (isVec (p.kOf i)) := by
  refine ⟨⟨by simp [copyG], by simp [copyG], fun k hk => ⟨hi, fun h => h⟩⟩, ?_, fun _ => by simp [copyG],
    1, by have := p.eMax_ge; omega, by simp [copyG]⟩
  have := p.g_pos
  simp [copyG]; omega
theorem so (G kd a b x : ℕ) (hG : G < p.NGr) (hk : kd < 32) (ha : a < p.g) (hb : b < p.g)
    (hx : x < p.X) : p.enc G kd a b x < p.sz ∧ p.kOf (p.enc G kd a b x) = kd :=
  ⟨p.enc_lt G kd a b x hG hk ha hb hx, p.kOf_enc G kd a b x hk ha hb hx⟩
theorem validB_lt (kd b x : ℕ) (hv : p.validB kd b x = true) : kd < 27 := by
  by_contra h
  unfold validB at hv
  split at hv <;> first | omega | simp at hv
set_option maxHeartbeats 1000000 in
theorem compGate_ok (hp : p.Ok) (j t kd G a b x : ℕ) (hj : j < 4 ^ p.K) (hG : G < p.NGr)
    (ha : a < p.g) (hb : b < p.g) (hv : p.validB kd b x = true) :
    p.GOK (p.compGate j t kd G a b x) (isVec kd) ∧ p.GB (p.compGate j t kd G a b x) (isVec kd) := by
  have hkd := p.validB_lt kd b x hv
  have hK := p.eMax_ge
  have hQP := p.Q_le_P
  have hPX := hp.P_le
  have hWX := hp.W_le
  have hQ := p.Q_pos
  have hg := p.g_pos
  have hMW : 0 < p.MW := Nat.pow_pos (by norm_num)
  have hw : ∀ r, r < p.g → Net.wire p.c0 p.K j (G * p.g + r) < p.N := fun r hr =>
    Net.wire_lt p.c0 p.K j _ hp.c0_ge hj (p.pos_lt G r hp.c0_le hG hr)
  have hkp : ∀ r w, r < p.N → w < p.X → p.kpos r w < p.sz ∧ p.kOf (p.kpos r w) = 0 :=
    fun r w hr hw' => ⟨p.kpos_lt r w hp.c0_le hr hw',
      p.kOf_enc _ _ _ _ _ (by norm_num) (Nat.mod_lt _ hg) hg hw'⟩
  interval_cases kd <;> simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  · 
    have hx : x < p.X := by omega
    unfold compGate
    split_ifs
    · obtain ⟨h1, h2⟩ := hkp _ x (hw a ha) hx
      refine ⟨⟨by simp [copyG], by simp [copyG], fun k _ => ⟨h1, fun _ => rfl⟩⟩, ?_, fun _ => by simp [copyG],
        1, by omega, by simp [copyG]⟩
      simp [copyG]; omega
    · refine ⟨⟨by simp [xorG], by simp [xorG], fun k hk => ?_⟩, by simp [xorG] <;> omega,
        fun _ => by simp [xorG], 1, by omega, by simp [xorG]⟩
      simp only [xorG] at hk ⊢
      obtain ⟨h1, h2⟩ := p.so G 26 k a x hG (by norm_num) hk ha hx
      exact ⟨h1, fun _ => rfl⟩
  · 
    have hx : x < p.X := by omega
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun _ => by simp [compGate, xorG], 1, by omega,
      by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    split_ifs
    · exact ⟨(hkp _ x (hw a ha) hx).1, fun _ => rfl⟩
    · exact ⟨(hkp _ x (hw b hb) hx).1, fun _ => rfl⟩
  · 
    have hx : x < p.X := by omega
    refine ⟨⟨hMW, hMW, fun k hk => ?_⟩, by simp [compGate, orSumG] <;> omega,
      fun h => by simp [isVec] at h, Nat.log 2 p.W + 1, by omega, rfl⟩
    simp only [compGate, orSumG] at hk ⊢
    exact ⟨(p.so G 1 a b x hG (by norm_num) ha hb hx).1, trivial⟩
  · 
    refine ⟨⟨by simp [compGate, orG] <;> omega, by simp [compGate, orG] <;> omega, fun k hk => ?_⟩,
      by simp [compGate, orG] <;> omega, fun h => by simp [isVec] at h, p.lq + 1, by omega,
      by simp [compGate, orG, p.two_Q]⟩
    simp only [compGate, orG] at hk ⊢
    have hx' : x * p.Q + k < p.X := by
      have : x * p.Q + k < p.Q * p.Q := by nlinarith
      unfold P at hPX; omega
    obtain ⟨h1, h2⟩ := p.so G 2 a b _ hG (by norm_num) ha hb hx'
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, norG] <;> omega, by simp [compGate, norG] <;> omega, fun k hk => ?_⟩,
      by simp [compGate, norG] <;> omega, fun h => by simp [isVec] at h, p.lq + 1, by omega,
      by simp [compGate, norG, p.two_Q]⟩
    simp only [compGate, norG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 3 a b (x + 1 + k) hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, norG] <;> omega, by simp [compGate, norG] <;> omega, fun k hk => ?_⟩,
      by simp [compGate, norG] <;> omega, fun h => by simp [isVec] at h, p.lq + 1, by omega,
      by simp [compGate, norG, p.two_Q]⟩
    simp only [compGate, norG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 3 a b k hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun h => by simp [isVec] at h, 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · obtain ⟨h1, h2⟩ := p.so G 3 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
    · obtain ⟨h1, h2⟩ := p.so G 4 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    have hx : x < p.X := by omega
    have hxq : x / p.Q < p.X := lt_of_le_of_lt (Nat.div_le_self _ _) hx
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun h => by simp [isVec] at h, 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · obtain ⟨h1, h2⟩ := p.so G 6 a b _ hG (by norm_num) ha hb hxq
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
    · obtain ⟨h1, h2⟩ := p.so G 2 a b x hG (by norm_num) ha hb hx
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    have hx : x < p.X := by omega
    have hxq : x / p.Q < p.X := lt_of_le_of_lt (Nat.div_le_self _ _) hx
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun _ => by simp [compGate, andG], 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · exact ⟨(p.so G 6 a b _ hG (by norm_num) ha hb hxq).1, fun _ => rfl⟩
    · exact ⟨(p.so G 0 a 0 x hG (by norm_num) ha hg hx).1, fun _ => rfl⟩
  · 
    have hx : x < p.X := by omega
    have hxq : x / p.Q < p.X := lt_of_le_of_lt (Nat.div_le_self _ _) hx
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun _ => by simp [compGate, andG], 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · exact ⟨(p.so G 6 a b _ hG (by norm_num) ha hb hxq).1, fun _ => rfl⟩
    · exact ⟨(p.so G 1 a b x hG (by norm_num) ha hb hx).1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun h => by simp [isVec] at h, 1, by omega, by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    have hx' : k * p.Q + x < p.X := by
      have : k * p.Q + x < p.Q * p.Q := by nlinarith
      unfold P at hPX; omega
    obtain ⟨h1, h2⟩ := p.so G 7 a b _ hG (by norm_num) ha hb hx'
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun _ => by simp [compGate, xorG], 1, by omega, by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    have hx' : k * p.Q + x < p.X := by
      have : k * p.Q + x < p.Q * p.Q := by nlinarith
      unfold P at hPX; omega
    obtain ⟨h1, h2⟩ := p.so G 8 a b _ hG (by norm_num) ha hb hx'
    rw [h2]; exact ⟨h1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun _ => by simp [compGate, xorG], 1, by omega, by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    have hx' : k * p.Q + x < p.X := by
      have : k * p.Q + x < p.Q * p.Q := by nlinarith
      unfold P at hPX; omega
    obtain ⟨h1, h2⟩ := p.so G 9 a b _ hG (by norm_num) ha hb hx'
    rw [h2]; exact ⟨h1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, norG] <;> omega, by simp [compGate, norG] <;> omega, fun k hk => ?_⟩,
      by simp [compGate, norG] <;> omega, fun h => by simp [isVec] at h, p.lq + 1, by omega,
      by simp [compGate, norG, p.two_Q]⟩
    simp only [compGate, norG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 10 a b (x + 1 + k) hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun h => by simp [isVec] at h, 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · obtain ⟨h1, h2⟩ := p.so G 10 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
    · obtain ⟨h1, h2⟩ := p.so G 13 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun _ => by simp [compGate, andG], 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · exact ⟨(p.so G 14 a b x hG (by norm_num) ha hb (by omega)).1, fun _ => rfl⟩
    · exact ⟨(p.so G 11 a b x hG (by norm_num) ha hb (by omega)).1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun _ => by simp [compGate, andG], 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · exact ⟨(p.so G 14 a b x hG (by norm_num) ha hb (by omega)).1, fun _ => rfl⟩
    · exact ⟨(p.so G 12 a b x hG (by norm_num) ha hb (by omega)).1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun _ => by simp [compGate, xorG], 1, by omega, by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    have hx' : k < p.X := by
      omega
    obtain ⟨h1, h2⟩ := p.so G 15 a b _ hG (by norm_num) ha hb hx'
    rw [h2]; exact ⟨h1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun _ => by simp [compGate, xorG], 1, by omega, by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    have hx' : k < p.X := by
      omega
    obtain ⟨h1, h2⟩ := p.so G 16 a b _ hG (by norm_num) ha hb hx'
    rw [h2]; exact ⟨h1, fun _ => rfl⟩
  · 
    refine ⟨⟨by simp [compGate, laneG], by simp [compGate, laneG], fun k hk => ?_⟩,
      by simp [compGate, laneG] <;> omega, fun h => by simp [isVec] at h, 1, by omega,
      by simp [compGate, laneG]⟩
    simp only [compGate, laneG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 17 a b 0 hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, rfl, hv⟩
  · 
    refine ⟨⟨by simp [compGate, laneG], by simp [compGate, laneG], fun k hk => ?_⟩,
      by simp [compGate, laneG] <;> omega, fun h => by simp [isVec] at h, 1, by omega,
      by simp [compGate, laneG]⟩
    simp only [compGate, laneG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 18 a b 0 hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, rfl, hv⟩
  · 
    refine ⟨⟨by simp [compGate, norG] <;> omega, by simp [compGate, norG] <;> omega, fun k hk => ?_⟩,
      by simp [compGate, norG] <;> omega, fun h => by simp [isVec] at h, Nat.log 2 p.W + 1, by omega,
      by simp [compGate, norG, MW]⟩
    simp only [compGate, norG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 20 a b (x + 1 + k) hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun h => by simp [isVec] at h, 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · obtain ⟨h1, h2⟩ := p.so G 20 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
    · obtain ⟨h1, h2⟩ := p.so G 21 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun h => by simp [isVec] at h, 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · obtain ⟨h1, h2⟩ := p.so G 22 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
    · obtain ⟨h1, h2⟩ := p.so G 19 a b x hG (by norm_num) ha hb (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, xorG], by simp [compGate, xorG], fun k hk => ?_⟩,
      by simp [compGate, xorG] <;> omega, fun h => by simp [isVec] at h, 1, by omega,
      by simp [compGate, xorG]⟩
    simp only [compGate, xorG] at hk ⊢
    obtain ⟨h1, h2⟩ := p.so G 23 a b k hG (by norm_num) ha hb (by omega)
    rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, exactG] <;> omega, by simp [compGate, exactG] <;> omega, fun k hk => ?_⟩,
      by simp [compGate, exactG] <;> omega, fun h => by simp [isVec] at h, p.c0 + 1, by omega,
      by simp [compGate, exactG, p.two_g]⟩
    simp only [compGate, exactG] at hk ⊢
    split_ifs with hkg
    · obtain ⟨h1, h2⟩ := p.so G 24 a k 0 hG (by norm_num) ha hkg (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
    · obtain ⟨h1, h2⟩ := p.so G 5 a (k - p.g) 0 hG (by norm_num) ha (by omega) (by omega)
      rw [h2]; exact ⟨h1, fun h => by simp [isVec] at h⟩
  · 
    refine ⟨⟨by simp [compGate, andG], by simp [compGate, andG], fun k hk => ?_⟩,
      by simp [compGate, andG] <;> omega, fun _ => by simp [compGate, andG], 2, by omega,
      by simp [compGate, andG]⟩
    simp only [compGate, andG] at hk ⊢
    split_ifs
    · exact ⟨(p.so G 25 a b 0 hG (by norm_num) ha hb (by omega)).1, fun _ => rfl⟩
    · exact ⟨(p.so G 0 a 0 x hG (by norm_num) ha hg (by omega)).1, fun _ => rfl⟩
theorem node_ok (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) :
    p.GOK (p.gate ℓ i) (isVec (p.kOf i)) ∧ p.GB (p.gate ℓ i) (isVec (p.kOf i)) := by
  by_cases h0 : ℓ = 0
  · subst h0; rw [p.gate_zero]; exact p.copy_ok i hi
  by_cases h1 : ℓ ≤ 19 * 4 ^ p.K
  · unfold gate
    rw [if_neg h0, if_pos h1]
    split_ifs with hc
    · rw [Bool.and_eq_true] at hc
      exact p.compGate_ok hp _ _ _ _ _ _ _ (by omega) (p.GOf_lt i hi) (p.aOf_lt i) (p.bOf_lt i) hc.2
    · exact p.copy_ok i hi
  · have hd : ℓ = p.depth := by unfold depth at hℓ ⊢; omega
    subst hd
    by_cases hr : p.kOf i = 0 ∧ p.validB 0 (p.bOf i) (p.xOf i) = true
    · have hx : p.xOf i < p.P := by
        have := hr.2; simp [validB] at this; exact this.2
      have hi' := p.enc_dec i
      rw [hr.1] at hi'
      have hb0 : p.bOf i = 0 := by have := hr.2; simp [validB] at this; exact this.1
      rw [hb0] at hi'
      rw [← hi', p.gate_route _ _ _ (p.aOf_lt i) hx hp.P_le, hi', hr.1]
      have hf := Net.fout_lt p.c0 p.K _ hp.c0_ge (p.pos_lt _ _ hp.c0_le (p.GOf_lt i hi) (p.aOf_lt i))
      have hk := p.kpos_lt _ (p.xOf i) hp.c0_le hf (p.xOf_lt i)
      have hK := p.eMax_ge
      have := p.g_pos
      refine ⟨⟨by simp [copyG], by simp [copyG], fun k _ => ⟨hk, fun _ => rfl⟩⟩, by simp [copyG]; omega,
        fun _ => by simp [copyG], 1, by omega, by simp [copyG]⟩
    · rw [p.gate_route_copy i hr]; exact p.copy_ok i hi
theorem wf (hp : p.Ok) : p.vc.WF := by
  intro ℓ h1 h2 i hi
  obtain ⟨⟨hm, he, hk⟩, -⟩ := p.node_ok hp ℓ i h2 hi
  exact ⟨hm, he, hk⟩
theorem md_pow (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) :
    ∃ e, e ≤ p.eMax ∧ p.vc.md ℓ i = 2 ^ e :=
  (p.node_ok hp ℓ i hℓ hi).2.2.2
theorem md_le (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) : p.vc.md ℓ i ≤ 2 ^ p.eMax := by
  obtain ⟨e, he, h⟩ := p.md_pow hp ℓ i hℓ hi
  rw [h]; exact Nat.pow_le_pow_right (by norm_num) he
theorem md_dvd (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) : p.vc.md ℓ i ∣ 2 ^ p.eMax := by
  obtain ⟨e, he, h⟩ := p.md_pow hp ℓ i hℓ hi
  rw [h]; exact Nat.pow_dvd_pow 2 he
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace CS494S.Sort
open CatalyticSorting494.Sorting CS494S.Cmp
namespace Prm
variable (p : Prm)
def sem (R : ℕ → ℕ) (kd G a b x s : ℕ) : Bool :=
  let xa := R (G * p.g + a)
  let xb := R (G * p.g + b)
  match kd with
  | 0 => xa.testBit (x * p.W + s)
  | 1 => Cmp.dd p.W xa xb x s
  | 2 => Cmp.DD p.W xa xb x
  | 3 => Cmp.SG p.W p.Q xa xb x
  | 4 => Cmp.NG p.W p.Q xa xb x
  | 5 => decide (xb = xa)
  | 6 => Cmp.U p.W p.Q xa xb x
  | 7 => Cmp.A p.W p.Q xa xb (x / p.Q) (x % p.Q)
  | 8 => Cmp.AX p.W p.Q xa xb (x / p.Q) (x % p.Q) s
  | 9 => Cmp.AD p.W p.Q xa xb (x / p.Q) (x % p.Q) s
  | 10 => Cmp.Z p.W p.Q xa xb x
  | 11 => Cmp.XS p.W p.Q xa xb x s
  | 12 => Cmp.DS p.W p.Q xa xb x s
  | 13 => Cmp.NZ p.W p.Q xa xb x
  | 14 => Cmp.V p.W p.Q xa xb x
  | 15 => Cmp.BX p.W p.Q xa xb x s
  | 16 => Cmp.BD p.W p.Q xa xb x s
  | 17 => Cmp.XB p.W p.Q xa xb s
  | 18 => Cmp.DB p.W p.Q xa xb s
  | 19 => Cmp.XB p.W p.Q xa xb x
  | 20 => Cmp.DB p.W p.Q xa xb x
  | 21 => Cmp.ND p.W p.Q xa xb x
  | 22 => Cmp.T p.W p.Q xa xb x
  | 23 => Cmp.E p.W p.Q xa xb x
  | 24 => decide (xb < xa)
  | 25 => decide (srank p.g (fun c => R (G * p.g + c)) a = b)
  | 26 => decide (srank p.g (fun c => R (G * p.g + c)) a = b) && xa.testBit (x * p.W + s)
  | _ => false
theorem sem_item (R : ℕ → ℕ) (kd G a b x s : ℕ) (h : isVec kd = false) :
    p.sem R kd G a b x s = p.sem R kd G a b x 0 := by
  unfold sem
  split <;> first | rfl | simp [isVec] at h
def KH (R : ℕ → ℕ) (kd : ℕ) (v : ℕ → ℕ → Bool) : Prop :=
  ∀ G a b x s, G < p.NGr → a < p.g → b < p.g → p.validB kd b x = true →
    (isVec kd = true → s < p.W) → v (p.enc G kd a b x) s = p.sem R kd G a b x s
def Hold (R : ℕ → ℕ) (t : ℕ) (v : ℕ → ℕ → Bool) : Prop :=
  ∀ kd, stg kd ≤ t → t ≤ lst kd → p.KH R kd v
def Hold0 (Y : ℕ → ℕ) (v : ℕ → ℕ → Bool) : Prop :=
  ∀ r w s, r < p.N → w < p.P → s < p.W → v (p.kpos r w) s = (Y r).testBit (w * p.W + s)
def evalG (v : ℕ → ℕ → Bool) (gt : Gt) (s : ℕ) : Bool :=
  decide ((∑ k ∈ Finset.range gt.fanin,
    p.vc.edgeVal (isVec (p.kOf (gt.src k))) (v (gt.src k)) (gt.sel k) s) % gt.md = gt.ex) != gt.pol
theorem val_gate (iv : ℕ → ℕ → Bool) (ℓ i s : ℕ) :
    p.vc.valAt iv (ℓ + 1) i s = p.evalG (p.vc.valAt iv ℓ) (p.gate (ℓ + 1) i) s := rfl
theorem evalG_copy (v : ℕ → ℕ → Bool) (j s : ℕ) :
    p.evalG v (copyG j) s = if isVec (p.kOf j) then v j s else v j 0 := by
  unfold evalG copyG
  simp only [Finset.sum_range_one]
  cases isVec (p.kOf j) <;> simp [VC.edgeVal] <;> cases v j _ <;> simp
theorem valid_x (hp : p.Ok) (kd b x : ℕ) (hv : p.validB kd b x = true) : x < p.X := by
  have := p.validB_lt kd b x hv
  have hQP := p.Q_le_P
  have hPX := hp.P_le
  have hWX := hp.W_le
  have hX0 := p.X_pos
  interval_cases kd <;> simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv <;>
    omega
theorem src_item (hp : p.Ok) (R : ℕ → ℕ) (kd : ℕ) (v : ℕ → ℕ → Bool) (hK : p.KH R kd v)
    (hvec : isVec kd = false) (G a b x : ℕ) (hG : G < p.NGr) (ha : a < p.g) (hb : b < p.g)
    (hv : p.validB kd b x = true) (s : ℕ) :
    p.vc.edgeVal (isVec (p.kOf (p.enc G kd a b x))) (v (p.enc G kd a b x)) .al s =
      (p.sem R kd G a b x 0).toNat := by
  rw [p.kOf_enc _ _ _ _ _ (by have := p.validB_lt _ _ _ hv; omega) ha hb (p.valid_x hp _ _ _ hv), hvec]
  simp only [VC.edgeVal, Bool.false_eq_true, if_false]
  rw [hK G a b x 0 hG ha hb hv (by simp [hvec])]
theorem src_vec (hp : p.Ok) (R : ℕ → ℕ) (kd : ℕ) (v : ℕ → ℕ → Bool) (hK : p.KH R kd v)
    (hvec : isVec kd = true) (G a b x : ℕ) (hG : G < p.NGr) (ha : a < p.g) (hb : b < p.g)
    (hv : p.validB kd b x = true) (s : ℕ) (hs : s < p.W) :
    p.vc.edgeVal (isVec (p.kOf (p.enc G kd a b x))) (v (p.enc G kd a b x)) .al s =
      (p.sem R kd G a b x s).toNat := by
  rw [p.kOf_enc _ _ _ _ _ (by have := p.validB_lt _ _ _ hv; omega) ha hb (p.valid_x hp _ _ _ hv), hvec]
  simp only [VC.edgeVal, if_true]
  rw [hK G a b x s hG ha hb hv (fun _ => hs)]
theorem src_sum (hp : p.Ok) (R : ℕ → ℕ) (kd : ℕ) (v : ℕ → ℕ → Bool) (hK : p.KH R kd v)
    (hvec : isVec kd = true) (G a b x : ℕ) (hG : G < p.NGr) (ha : a < p.g) (hb : b < p.g)
    (hv : p.validB kd b x = true) (s : ℕ) :
    p.vc.edgeVal (isVec (p.kOf (p.enc G kd a b x))) (v (p.enc G kd a b x)) .sum s =
      ∑ t ∈ Finset.range p.W, (p.sem R kd G a b x t).toNat := by
  rw [p.kOf_enc _ _ _ _ _ (by have := p.validB_lt _ _ _ hv; omega) ha hb (p.valid_x hp _ _ _ hv), hvec]
  simp only [VC.edgeVal, if_true]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hK G a b x t hG ha hb hv (fun _ => Finset.mem_range.1 ht)]
theorem src_lane (hp : p.Ok) (R : ℕ → ℕ) (kd : ℕ) (v : ℕ → ℕ → Bool) (hK : p.KH R kd v)
    (hvec : isVec kd = true) (G a b x : ℕ) (hG : G < p.NGr) (ha : a < p.g) (hb : b < p.g)
    (hv : p.validB kd b x = true) (t s : ℕ) (ht : t < p.W) :
    p.vc.edgeVal (isVec (p.kOf (p.enc G kd a b x))) (v (p.enc G kd a b x)) (.lane t) s =
      (p.sem R kd G a b x t).toNat := by
  simp only [VC.edgeVal]
  rw [hK G a b x t hG ha hb hv (fun _ => ht)]
theorem or_tbl (c md : ℕ) (h : c < md) : (decide (c % md = 0) != true) = decide (0 < c) := by
  rw [Nat.mod_eq_of_lt h]; rcases Nat.eq_zero_or_pos c with h0 | h0 <;> simp [h0] <;> omega
theorem nor_tbl (c md : ℕ) (h : c < md) : (decide (c % md = 0) != false) = decide (c = 0) := by
  rw [Nat.mod_eq_of_lt h]; simp
theorem exact_tbl (c md q : ℕ) (h : c < md) : (decide (c % md = q) != false) = decide (c = q) := by
  rw [Nat.mod_eq_of_lt h]; simp
theorem and_tbl (b1 b2 : Bool) :
    (decide ((b1.toNat + b2.toNat) % 4 = 2) != false) = (b1 && b2) := by
  cases b1 <;> cases b2 <;> decide
theorem xor_tbl (c : ℕ) : (decide (c % 2 = 1) != false) = decide (c % 2 = 1) := by simp
theorem lane_tbl (b : Bool) : (decide (b.toNat % 2 = 1) != false) = b := by cases b <;> decide
theorem xor2_tbl (b1 b2 : Bool) :
    (decide ((b1.toNat + b2.toNat) % 2 = 1) != false) = (b1 != b2) := by
  cases b1 <;> cases b2 <;> decide
theorem cnt_shift (n j : ℕ) (f : ℕ → Bool) :
    cnt n (fun i => decide (j < i) && f i) = ∑ k ∈ Finset.range (n - 1 - j), (f (j + 1 + k)).toNat := by
  rw [cnt_eq_sum]
  by_cases hn : j + 1 ≤ n
  · rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_Ico_eq_sum_range]
    have h0 : ∑ i ∈ Finset.range (j + 1), (decide (j < i) && f i).toNat = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have : ¬ j < i := by simp at hi; omega
      simp [this]
    rw [h0, zero_add, show n - (j + 1) = n - 1 - j by omega]
    apply Finset.sum_congr rfl
    intro k _
    have hk : j < j + 1 + k := by omega
    simp only [hk, decide_true, Bool.true_and]
  · rw [show n - 1 - j = 0 by omega, Finset.sum_range_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have : ¬ j < i := by simp at hi; omega
    simp [this]
theorem stg_lt (kd : ℕ) (h : stg kd ≠ 0) : kd < 27 := by
  by_contra h'
  unfold stg at h
  split at h <;> omega
theorem hold_step (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (j t : ℕ) (hj : j < 4 ^ p.K)
    (ht1 : 1 ≤ t) (ht : t + 1 ≤ 18)
    (hH : p.Hold R t (p.vc.valAt iv (19 * j + t)))
    (hC : ∀ kd, stg kd = t + 1 → p.KH R kd (p.vc.valAt iv (19 * j + t + 1))) :
    p.Hold R (t + 1) (p.vc.valAt iv (19 * j + t + 1)) := by
  intro kd h1 h2
  by_cases hs : stg kd = t + 1
  · exact hC kd hs
  have hK := hH kd (by omega) (by omega)
  intro G a b x s hG ha hb hv hsv
  have hkd := p.validB_lt _ _ _ hv
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + t + 1 = 19 * j + (t + 1) by ring,
    p.gate_copy j (t + 1) _ (by omega) (by omega) hj]
  · rw [p.evalG_copy, p.kOf_enc _ _ _ _ _ (by omega) ha hb hx]
    cases hvk : isVec kd
    · rw [if_neg (by simp), hK G a b x 0 hG ha hb hv (by simp [hvk]), p.sem_item R kd G a b x s hvk]
    · rw [if_pos rfl, hK G a b x s hG ha hb hv hsv]
  · rw [p.kOf_enc _ _ _ _ _ (by omega) ha hb hx]
    have : isComp (t + 1) kd = false := by
      unfold isComp
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff]
      refine ⟨Ne.symm hs, Or.inr (by simp; omega)⟩
    rw [this, Bool.false_and]
end Prm
end CS494S.Sort
end


