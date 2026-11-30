-- Prove2me | solution 1 for IOM.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T21:16:27.378726+00:00
-- url     : https://prove2.me/submissions/1fe7fca7-075b-4821-87fc-27b7046c5d3c

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_8e.hex_33.Thm_IOM_switching_lemma
import Theorems.hex_9d.hex_68.Thm_IOM_gcmPoly_irreducible
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.List

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
/-! # Corollary 4 (IOM 2012, p. 12): authenticity with 96-bit nonces — Blueprint

Route: B (`simAdv`) simulates the authenticity experiment of `A` with a block-function oracle E
(it queries E 0 = L once, then the counters of each encryption query, then only `ctr96 N` for a
decryption query; it outputs `true` as soon as a decryption query is valid).  It aborts
(`ret false`) when a query would violate the resource/96-bit/no-trivial-query guard `Good`.

* PartS: in the permutation world B ⇒ 1 whenever A forges (guard never fires on real paths, and
  the first valid non-trivial decryption is exactly the forgery), and B makes ≤ 1 + σ + q + q'
  block queries on EVERY path (the guard enforces the counts).
* switching_lemma (imported Open sibling) replaces the permutation by a random function.
* PartK1/K2: in the random-function world, Pr[B ⇒ 1] ≤ q'(ℓA+1)/2^τ: every decryption query is
  valid with probability ≤ (ℓA+1)/2^τ given the (96-bit, distinct-nonce) encryption transcript
  (`key_count`: counting over the set of functions consistent with the transcript), union bound by
  induction on A.
* PartU: algebra (counter points, GHASH almost-XOR-universality, counting a msb-fibre).
-/
/-! ## Definitions -/
/-- `N ‖ 0^31 1`, the initial counter of a 96-bit nonce (Fig. 1). -/
def ctr96 (N : Bits) : Block := Block.ofBits (N ++ zeros 31 ++ [true])

/-- The counter blocks `I[1], …, I[m]` of a 96-bit nonce. -/
def counterPts (N : Bits) (m : ℕ) : List Block := (List.range m).map fun j => inc^[j + 1] (ctr96 N)

/-- History of an authenticity run. -/
abbrev Hist := List (AuthQuery × AuthReply)

/-- Resources, domain, no trivial queries and 96-bit nonces, on a history. -/
def Good (τ q q' σ ℓN ℓA : ℕ) (h : Hist) : Prop :=
  AuthTranscriptOk τ q q' σ ℓN ℓA h ∧
    ∀ z ∈ h, z.1.elim (fun x => x.1.length = 96) (fun y => y.1.length = 96)

/-- The guard of the simulation: the history extended by the new query (reply placeholder `⊥`). -/
def Guard (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) : Prop :=
  Good τ q q' σ ℓN ℓA (h ++ [(x, .inr none)])

/-- Query the blocks in order, then continue with the list of replies. -/
def queryList : List Block → (List Block → OracleAdv Block Block) → OracleAdv Block Block
  | [], k => k []
  | x :: xs, k => .query x fun y => queryList xs fun ys => k (y :: ys)

/-- The reply of `GCM-ℰ` computed from `L = E 0`, `E I[0]` and `(E I[1], …, E I[m])`. -/
noncomputable def encReply (τ : ℕ) (L e0 : Block) (stream : List Block) (A M : Bits) : Bits × Bits :=
  let C := xorBits M (msb M.length ((stream.map Block.toBits).flatten))
  (C, msb τ (e0 ^^^ ghash L A C).toBits)

/-- Whether `GCM-𝒟` accepts `(N, A, C, T)` (tag check and domain), given `L = E 0`, `e0 = E I[0]`. -/
noncomputable def decValid (τ : ℕ) (L e0 : Block) (N A C T : Bits) : Bool :=
  decide ((1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2)) ∧ T = msb τ (e0 ^^^ ghash L A C).toBits)

/-- The simulation of `A` given `L = E 0` and the history so far. -/
noncomputable def sim (τ q q' σ ℓN ℓA : ℕ) (L : Block) : AuthAdv → Hist → OracleAdv Block Block
  | .ret _, _ => .ret false
  | .sample p k, h => .sample p fun i => sim τ q q' σ ℓN ℓA L (k i) h
  | .query x k, h =>
    if Guard τ q q' σ ℓN ℓA h x then
      match x with
      | .inl (N, A, M) =>
        queryList (ctr96 N :: counterPts N (blockLen 128 M)) fun vs =>
          sim τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
            (h ++ [(x, .inl (encReply τ L (vs.headD 0) vs.tail A M))])
      | .inr (N, A, C, T) =>
        .query (ctr96 N) fun e0 =>
          if decValid τ L e0 N A C T then .ret true
          else sim τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(x, .inr none)])
    else .ret false

/-- The block-function adversary B. -/
noncomputable def simAdv (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) : OracleAdv Block Block :=
  .query 0 fun L => sim τ q q' σ ℓN ℓA L A []

/-- The encryption records `(N, A, M, C, T)` of a history. -/
def encRecs : Hist → List (Bits × Bits × Bits × Bits × Bits)
  | [] => []
  | (.inl (N, A, M), .inl (C, T)) :: t => (N, A, M, C, T) :: encRecs t
  | _ :: t => encRecs t

/-- The block functions consistent with the encryption records. -/
noncomputable def Sset (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits)) : Finset (Block → Block) :=
  Finset.univ.filter fun F => ∀ e ∈ R, gcmEnc τ F e.1 e.2.1 e.2.2.1 = (e.2.2.2.1, e.2.2.2.2)

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
namespace PartU
open IOM
variable {α : Type*}
open IOM
variable {α : Type*}
/-! ## PartU -/
/-! ## chunks -/
/-- Specification of `toChunks`. -/
def ch (n : ℕ) (l : List α) : List (List α) :=
  if h : l = [] ∨ n = 0 then (if l = [] then [] else [l]) else l.take n :: ch n (l.drop n)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l ≠ [] := h.1
  have : 0 < l.length := List.length_pos_iff.mpr this
  simp; omega

theorem ch_eq (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) : ch n l = l.take n :: ch n (l.drop n) := by
  rw [ch]; simp [hl, hn.ne']

theorem ch_nil (n : ℕ) : ch n ([] : List α) = [] := by rw [ch]; simp

theorem go_eq (n : ℕ) (hn : 0 < n) (xs : List α) :
    ∀ (acc1 : Array α) (acc2 : Array (List α)), 0 < acc1.size → acc1.size ≤ n →
      List.toChunks.go n xs acc1 acc2 = acc2.toList ++ ch n (acc1.toList ++ xs) := by
  induction xs with
  | nil =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go, List.append_nil, Array.toList_push]
    have hne : acc1.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h1)
    rw [ch_eq n hn _ hne]
    have h3 : acc1.toList.length ≤ n := by simpa using h2
    rw [List.take_of_length_le h3, List.drop_of_length_le h3, ch_nil]
  | cons x xs ih =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go]
    by_cases hs : acc1.size = n
    · have hb : (acc1.size == n) = true := by simpa using hs
      simp only [hb, if_true]
      rw [ih _ _ (by simp) (by simp; omega)]
      have hne : acc1.toList ++ x :: xs ≠ [] := by simp
      rw [ch_eq n hn _ hne]
      have h3 : acc1.toList.length = n := by simpa using hs
      have e1 : (acc1.toList ++ x :: xs).take n = acc1.toList := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (le_of_eq h3)
      have h4 : (acc1.toList ++ x :: xs).drop n = x :: xs := by
        rw [List.drop_append_of_le_length (by omega)]; simp [h3]
      rw [e1, h4]; simp
    · have hb : (acc1.size == n) = false := by simpa using hs
      simp only [hb]
      have hsz : (acc1.push x).size ≤ n := by simp; omega
      rw [ih _ _ (by simp) hsz]
      simp

theorem toChunks_eq (n : ℕ) (hn : 0 < n) (l : List α) : l.toChunks n = ch n l := by
  cases l with
  | nil => simp [List.toChunks, ch_nil]
  | cons x xs =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show List.toChunks.go (n+1) xs #[x] #[] = _
    rw [go_eq (n+1) hn xs _ _ (by simp) (by simp)]
    simp

theorem ch_spec (n : ℕ) (hn : 0 < n) : ∀ (m : ℕ) (l : List α), l.length = n * m →
    (ch n l).length = m ∧ (∀ c ∈ ch n l, c.length = n) ∧ (ch n l).flatten = l := by
  intro m
  induction m with
  | zero => intro l hl; simp at hl; subst hl; simp [ch_nil]
  | succ m ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl; omega
    rw [ch_eq n hn l hne]
    have hd : (l.drop n).length = n * m := by simp [hl, Nat.mul_succ]
    obtain ⟨h1, h2, h3⟩ := ih _ hd
    have ht : (l.take n).length = n := by simp [hl, Nat.mul_succ]
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ht
      · exact h2 c hc
    · simp [h3]

/-! ## int, str, blocks -/
theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

/-! ## inc -/
theorem msb_len (X : Bits) (hX : X.length = 128) : (msb 96 X).length = 96 := by
  simp [msb, hX]

theorem lsb_len (X : Bits) (hX : X.length = 128) : (lsb 32 X).length = 32 := by
  simp [lsb, hX]

theorem msb_lsb (X : Bits) (hX : X.length = 128) : msb 96 X ++ lsb 32 X = X := by
  unfold msb lsb
  rw [hX]
  exact List.take_append_drop 96 X

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem msb_append (A B : Bits) (hA : A.length = 96) : msb 96 (A ++ B) = A := by
  simp [msb, hA]

theorem lsb_append (A B : Bits) (hB : B.length = 32) (hA : A.length = 96) : lsb 32 (A ++ B) = B := by
  unfold lsb
  simp [hA, hB]

theorem inc_iterate (X : Block) (k : ℕ) :
    inc^[k] X = Block.ofBits (msb 96 X.toBits ++
      str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)) := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    have := int_lt (lsb 32 X.toBits)
    rw [lsb_len _ (length_toBits X)] at this
    rw [Nat.mod_eq_of_lt this, str_int _ (lsb_len _ (length_toBits X)), msb_lsb _ (length_toBits X),
      ofBits_toBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inc
    have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
      simp [hA, length_str]
    rw [toBits_ofBits _ hl, msb_append _ _ hA, lsb_append _ _ (length_str _ _) hA, int_str]
    congr 3
    omega

/-! ## the collision set -/

end PartU
end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
namespace PartU
open IOM
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## polynomials -/
theorem coeff_toPoly (a : Block) (k : ℕ) :
    (toPoly a).coeff k = if k < 128 ∧ a.getMsbD k = true then 1 else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 128
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · by_cases hb : a.getMsbD k = true <;> simp [hb, hk]
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j _
      have : k ≠ (j : ℕ) := by have := j.2; omega
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]

theorem toPoly_xor (a b : Block) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  rw [Polynomial.coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, BitVec.getMsbD_xor]
  by_cases hk : k < 128
  · cases h1 : a.getMsbD k <;> cases h2 : b.getMsbD k <;> simp [hk] <;> decide
  · simp [hk]

theorem toPoly_zero : toPoly 0 = 0 := by
  ext k; rw [coeff_toPoly]; simp

theorem sum_testBit (c : ℕ → Bool) (n : ℕ) :
    ∀ j, (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0).testBit j =
      (decide (j < n) && c (n - 1 - j)) := by
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range (n + 1), if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
          2 * (if c i = true then 2 ^ (n - 1 - i) else 0) := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [hs]
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases hc : c n <;> simp [hc, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0)) / 2 =
          ∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0 := by
        split_ifs <;> omega
      rw [this, ih j]
      have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [e]
      by_cases h : j < n <;> simp [h]

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (i : ℕ) (hi : i < 128) :
    (ofPoly f).getMsbD i = decide (f.coeff i = 1) := by
  unfold ofPoly
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD_ofNat]
  have h1 := sum_testBit (fun i => decide (f.coeff i = 1)) 128 (127 - i)
  rw [← Fin.sum_univ_eq_sum_range (fun i => if decide (f.coeff i = 1) = true then 2 ^ (128 - 1 - i) else 0)] at h1
  simp only [decide_eq_true_eq] at h1
  have e : 128 - 1 - (127 - i) = i := by omega
  have e2 : (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (128 - 1 - (i : ℕ)) else 0) =
      (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) := by
    funext i; rfl
  rw [e2] at h1
  have h127 : 127 - i < 128 := by omega
  simp [hi, h127] at h1 ⊢
  rw [h1]
  simp
  rw [show 127 - (127 - i) = i by omega]

theorem zmod2_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem toPoly_ofPoly (f : (ZMod 2)[X]) (hf : f.degree < 128) : toPoly (ofPoly f) = f := by
  ext k
  rw [coeff_toPoly]
  by_cases hk : k < 128
  · rw [getMsbD_ofPoly f k hk]
    rcases zmod2_eq (f.coeff k) with h | h <;> simp [h, hk]
  · have : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hf ?_
      exact_mod_cast (not_lt.mp hk)
    simp [hk, this]

/-! ## the field model -/
instance factIrr : Fact (Irreducible gcmPoly) := ⟨IOM.gcmPoly_irreducible⟩

abbrev K := AdjoinRoot gcmPoly

noncomputable def φ (a : Block) : K := AdjoinRoot.mk gcmPoly (toPoly a)

theorem gcmPoly_monic : gcmPoly.Monic := by
  unfold gcmPoly
  monicity!

theorem gcmPoly_natDegree : gcmPoly.natDegree = 128 := by
  unfold gcmPoly
  compute_degree!

theorem gcmPoly_degree : gcmPoly.degree = 128 := by
  rw [Polynomial.degree_eq_natDegree gcmPoly_monic.ne_zero, gcmPoly_natDegree]; rfl

theorem φ_xor (a b : Block) : φ (a ^^^ b) = φ a + φ b := by
  unfold φ; rw [toPoly_xor, map_add]

theorem φ_zero : φ 0 = 0 := by
  unfold φ; rw [toPoly_zero, map_zero]

theorem φ_inj (a b : Block) (h : φ a = φ b) : a = b := by
  unfold φ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have hd : (toPoly a - toPoly b).degree < gcmPoly.degree := by
    rw [gcmPoly_degree]
    have := (Polynomial.degree_lt_iff_coeff_zero (toPoly a - toPoly b) 128).mpr (by
      intro m hm
      have hm' : ¬ m < 128 := by omega
      rw [Polynomial.coeff_sub, coeff_toPoly, coeff_toPoly]; simp [hm'])
    simpa using this
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hd
  have h1 : toPoly a = toPoly b := sub_eq_zero.mp h0
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun p => p.coeff i) h1
  simp only [coeff_toPoly, hi, true_and] at this
  cases ha : a.getMsbD i <;> cases hb : b.getMsbD i <;> simp_all

theorem φ_ne_zero (a : Block) (h : a ≠ 0) : φ a ≠ 0 := by
  intro h0
  exact h (φ_inj a 0 (by rw [h0, φ_zero]))

theorem φ_gmul (a b : Block) : φ (gmul a b) = φ a * φ b := by
  unfold gmul φ
  have hd : ((toPoly a * toPoly b) %ₘ gcmPoly).degree < 128 := by
    have := Polynomial.degree_modByMonic_lt (toPoly a * toPoly b) gcmPoly_monic
    rwa [gcmPoly_degree] at this
  rw [toPoly_ofPoly _ hd]
  have : AdjoinRoot.mk gcmPoly ((toPoly a * toPoly b) %ₘ gcmPoly) =
      AdjoinRoot.mk gcmPoly (toPoly a * toPoly b) := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div (toPoly a * toPoly b) gcmPoly]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [this, map_mul]

/-! ## the hash polynomial -/
theorem sum_zipIdx {M : Type*} [AddCommMonoid M] {α : Type*} (l : List α) (f : α × ℕ → M) :
    (l.zipIdx.map f).sum = ∑ i : Fin l.length, f (l[i], (i : ℕ)) := by
  have : l.zipIdx = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The polynomial `∑ φ(X[j]) T^(x-j)` over `K`. -/
noncomputable def Pl (l : List Bits) : K[X] :=
  ∑ i : Fin l.length, C (φ (Block.ofBits l[i])) * Polynomial.X ^ (l.length - (i : ℕ))

theorem coeff_Pl (l : List Bits) (k : ℕ) :
    (Pl l).coeff k = if h : 1 ≤ k ∧ k ≤ l.length then φ (Block.ofBits (l[l.length - k]'(by omega))) else 0 := by
  unfold Pl
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l.length - k, by omega⟩]
    · simp; omega
    · intro j _ hj
      have : k ≠ l.length - (j : ℕ) := by
        intro e; apply hj; apply Fin.ext; simp; omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have : k ≠ l.length - (j : ℕ) := by have := j.2; omega
    simp [this]

theorem ch_getElem (n : ℕ) (hn : 0 < n) : ∀ (i : ℕ) (l : List α) (h : i < (ch n l).length),
    (ch n l)[i] = (l.drop (n * i)).take n := by
  intro i
  induction i with
  | zero =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    simp [ch_eq n hn l hne]
  | succ i ih =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    have h' := h
    simp only [ch_eq n hn l hne, List.length_cons] at h'
    simp only [ch_eq n hn l hne, List.getElem_cons_succ]
    rw [ih _ (by omega), List.drop_drop]
    congr 2
    rw [Nat.mul_succ]; omega

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

theorem natDegree_Pl (l : List Bits) : (Pl l).natDegree ≤ l.length := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Pl, dif_neg (by omega)]

theorem coeff_Pl' (l : List Bits) (i : ℕ) (hi : i < l.length) :
    (Pl l).coeff (l.length - i) = φ (Block.ofBits l[i]) := by
  rw [coeff_Pl, dif_pos (by omega)]
  have e : l.length - (l.length - i) = i := by omega
  simp only [e]

theorem nz_pair (u v : Bits) (hu : u.length = 128) (hv : v.length = 128) (h : u ≠ v) :
    φ (Block.ofBits u) + φ (Block.ofBits v) ≠ 0 := by
  rw [← φ_xor]
  apply φ_ne_zero
  intro h0
  have := BitVec.xor_eq_zero_iff.mp h0
  apply h
  have h2 := congrArg Block.toBits this
  rwa [toBits_ofBits _ hu, toBits_ofBits _ hv] at h2

/-! ## card_msb -/
theorem card_msb (τ : ℕ) (hτ : τ ≤ 128) (T : Bits) (hT : T.length = τ) :
    {w : Block | msb τ w.toBits = T}.ncard = 2 ^ (128 - τ) := by
  let f : List.Vector Bool (128 - τ) → Block := fun Y => Block.ofBits (T ++ Y.1)
  have hlen : ∀ Y : List.Vector Bool (128 - τ), (T ++ Y.1).length = 128 := by
    intro Y; simp [hT, Y.2]; omega
  have hinj : Function.Injective f := by
    intro Y Y' h
    have h1 := congrArg Block.toBits h
    simp only [f] at h1
    rw [toBits_ofBits _ (hlen Y), toBits_ofBits _ (hlen Y')] at h1
    exact Subtype.ext (List.append_cancel_left h1)
  have hset : {w : Block | msb τ w.toBits = T} = Set.range f := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro h
      have hd : (w.toBits.drop τ).length = 128 - τ := by simp [length_toBits]
      refine ⟨⟨w.toBits.drop τ, hd⟩, ?_⟩
      simp only [f]
      have : T ++ w.toBits.drop τ = w.toBits := by
        rw [← h]; exact List.take_append_drop τ w.toBits
      rw [this, ofBits_toBits]
    · rintro ⟨Y, rfl⟩
      simp only [f]
      rw [toBits_ofBits _ (hlen Y)]
      simp [msb, hT]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_vector]
  simp

end PartU
end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
/-! ## PartU: algebra -/
alias card_msb := IOM.C4.PartU.card_msb

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
namespace PartU
open IOM
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## counter points -/
theorem int_append (a b : Bits) : int (a ++ b) = int a * 2 ^ b.length + int b := by
  unfold int
  rw [List.foldl_append, foldl_int]
  rfl

theorem ctr96_toBits (N : Bits) (hN : N.length = 96) :
    (ctr96 N).toBits = N ++ zeros 31 ++ [true] := by
  unfold ctr96
  apply toBits_ofBits
  simp [hN, zeros]

theorem inc_ctr96 (N : Bits) (hN : N.length = 96) (j : ℕ) (hj : j ≤ 2 ^ 32 - 2) :
    inc^[j] (ctr96 N) = Block.ofBits (N ++ str 32 (j + 1)) := by
  rw [inc_iterate, ctr96_toBits N hN]
  have h1 : msb 96 (N ++ zeros 31 ++ [true]) = N := by
    rw [List.append_assoc]; exact msb_append _ _ hN
  have h2 : lsb 32 (N ++ zeros 31 ++ [true]) = zeros 31 ++ [true] := by
    rw [List.append_assoc]
    exact lsb_append _ _ (by simp [zeros]) hN
  have h3 : int (zeros 31 ++ [true]) = 1 := by decide +kernel
  rw [h1, h2, h3, Nat.mod_eq_of_lt (by omega), add_comm]

theorem pt_ne_zero (N : Bits) (hN : N.length = 96) (j : ℕ) (hj : j ≤ 2 ^ 32 - 2) :
    inc^[j] (ctr96 N) ≠ 0 := by
  intro h
  rw [inc_ctr96 N hN j hj] at h
  have hl : (N ++ str 32 (j + 1)).length = 128 := by simp [hN, length_str]
  have h1 := congrArg Block.toBits h
  rw [toBits_ofBits _ hl] at h1
  have h2 := congrArg int h1
  rw [int_toBits, int_append, length_str, int_str] at h2
  have h0 : (0 : Block).toNat = 0 := by simp
  rw [h0, Nat.mod_eq_of_lt (by omega)] at h2
  omega

end PartU
end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias pt_ne_zero := IOM.C4.PartU.pt_ne_zero

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
namespace PartU
open IOM
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
theorem pt_inj (N N' : Bits) (hN : N.length = 96) (hN' : N'.length = 96) (j j' : ℕ)
    (hj : j ≤ 2 ^ 32 - 2) (hj' : j' ≤ 2 ^ 32 - 2)
    (h : inc^[j] (ctr96 N) = inc^[j'] (ctr96 N')) : N = N' ∧ j = j' := by
  rw [inc_ctr96 N hN j hj, inc_ctr96 N' hN' j' hj'] at h
  have hl : (N ++ str 32 (j + 1)).length = 128 := by simp [hN, length_str]
  have hl' : (N' ++ str 32 (j' + 1)).length = 128 := by simp [hN', length_str]
  have h1 := congrArg Block.toBits h
  rw [toBits_ofBits _ hl, toBits_ofBits _ hl'] at h1
  obtain ⟨e1, e2⟩ := List.append_inj h1 (by rw [hN, hN'])
  refine ⟨e1, ?_⟩
  have h2 := congrArg int e2
  rw [int_str, int_str, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  omega

end PartU
end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias pt_inj := IOM.C4.PartU.pt_inj

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
namespace PartU
open IOM
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## GHASH of a pair -/
/-- The padded string of `(A, C)`. -/
def TT (A C : Bits) : Bits :=
  A ++ zeros (128 * blockLen 128 A - A.length) ++ C ++ zeros (128 * blockLen 128 C - C.length) ++
    str 64 A.length ++ str 64 C.length

/-- The chunks of `(A, C)`. -/
def Xg (A C : Bits) : List Bits := (TT A C).toChunks 128

theorem length_TT (A C : Bits) : (TT A C).length = 128 * (blockLen 128 A + blockLen 128 C + 1) := by
  have h1 := len_le_blockLen A
  have h2 := len_le_blockLen C
  simp only [TT, List.length_append, zeros, List.length_replicate, length_str]
  omega

theorem Xg_eq (A C : Bits) : Xg A C = ch 128 (TT A C) := toChunks_eq 128 (by norm_num) _

theorem Xg_spec (A C : Bits) :
    (Xg A C).length = blockLen 128 A + blockLen 128 C + 1 ∧ (∀ c ∈ Xg A C, c.length = 128) ∧
      (Xg A C).flatten = TT A C := by
  rw [Xg_eq]
  exact ch_spec 128 (by norm_num) (blockLen 128 A + blockLen 128 C + 1) (TT A C) (by rw [length_TT])

theorem Xg_getElem (A C : Bits) (i : ℕ) (h : i < (Xg A C).length) :
    (Xg A C)[i] = ((TT A C).drop (128 * i)).take 128 := by
  have : (Xg A C)[i] = (ch 128 (TT A C))[i]'(by rw [← Xg_eq]; exact h) := by
    congr 1; exact Xg_eq A C
  rw [this, ch_getElem 128 (by norm_num)]

theorem Xg_last (A C : Bits) :
    (Xg A C)[blockLen 128 A + blockLen 128 C]'(by rw [(Xg_spec A C).1]; omega) =
      str 64 A.length ++ str 64 C.length := by
  rw [Xg_getElem]
  have hl : (A ++ zeros (128 * blockLen 128 A - A.length) ++ C ++
      zeros (128 * blockLen 128 C - C.length)).length = 128 * (blockLen 128 A + blockLen 128 C) := by
    have h1 := len_le_blockLen A
    have h2 := len_le_blockLen C
    simp only [List.length_append, zeros, List.length_replicate]; omega
  have e : TT A C = (A ++ zeros (128 * blockLen 128 A - A.length) ++ C ++
      zeros (128 * blockLen 128 C - C.length)) ++ (str 64 A.length ++ str 64 C.length) := by
    simp [TT]
  rw [e, List.drop_left' hl, List.take_of_length_le (by simp [length_str])]

theorem ghash_eq (L : Block) (A C : Bits) :
    ghash L A C = (Xg A C).foldl (fun Y Xj => gmul L (Y ^^^ Block.ofBits Xj)) 0 := rfl

theorem φ_fold (L : Block) (cs : List Bits) :
    ∀ (Y : Block) (n : ℕ),
    φ (cs.foldl (fun Y Xj => gmul L (Y ^^^ Block.ofBits Xj)) Y) =
      φ L ^ cs.length * φ Y +
        ((cs.zipIdx n).map fun p => φ (Block.ofBits p.1) * φ L ^ (n + cs.length - p.2)).sum := by
  induction cs with
  | nil => intro Y n; simp
  | cons c cs ih =>
    intro Y n
    rw [List.foldl_cons, ih, φ_gmul, φ_xor, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have : ∀ p ∈ cs.zipIdx (n + 1),
        φ (Block.ofBits p.1) * φ L ^ (n + 1 + cs.length - p.2) =
          φ (Block.ofBits p.1) * φ L ^ (n + (cs.length + 1) - p.2) := by
      intro p _; congr 2; omega
    rw [List.map_congr_left this]
    simp only [Nat.add_sub_cancel_left]
    ring

theorem φ_ghash_gen (L : Block) (A C : Bits) :
    φ (ghash L A C) = (Pl (Xg A C)).eval (φ L) := by
  rw [ghash_eq, φ_fold L _ 0 0, φ_zero, mul_zero, zero_add, Pl, Polynomial.eval_finsetSum]
  simp only [Nat.zero_add]
  rw [sum_zipIdx (Xg A C) (fun p => φ (Block.ofBits p.1) * φ L ^ ((Xg A C).length - p.2))]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem len_lt_of_le (n : ℕ) (h : n ≤ 2 ^ 64 - 1) : n < 2 ^ 64 := by omega

/-- The polynomial whose roots are the colliding keys. -/
noncomputable def Qg (A C A' C' : Bits) (c : Block) : K[X] :=
  Pl (Xg A C) + Pl (Xg A' C') + Polynomial.C (φ c)

theorem coeff_Qg (A C A' C' : Bits) (c : Block) (k : ℕ) (hk : 1 ≤ k) :
    (Qg A C A' C' c).coeff k = (Pl (Xg A C)).coeff k + (Pl (Xg A' C')).coeff k := by
  unfold Qg
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), add_zero]

theorem natDegree_Qg (A C A' C' : Bits) (ℓA : ℕ)
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA) (hℓ' : blockLen 128 A' + blockLen 128 C' ≤ ℓA)
    (c : Block) : (Qg A C A' C' c).natDegree ≤ ℓA + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Qg _ _ _ _ _ _ (by omega)]
  have h1 := natDegree_Pl (Xg A C)
  have h2 := natDegree_Pl (Xg A' C')
  rw [(Xg_spec A C).1] at h1
  rw [(Xg_spec A' C').1] at h2
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

theorem Qg_ne_zero (A C A' C' : Bits)
    (hA : A.length ≤ 2 ^ 64 - 1) (hC : C.length ≤ 2 ^ 64 - 1)
    (hA' : A'.length ≤ 2 ^ 64 - 1) (hC' : C'.length ≤ 2 ^ 64 - 1)
    (hne : (A, C) ≠ (A', C')) (c : Block) : Qg A C A' C' c ≠ 0 := by
  obtain ⟨hl1, hc1, hf1⟩ := Xg_spec A C
  obtain ⟨hl2, hc2, hf2⟩ := Xg_spec A' C'
  by_cases hlen : A.length = A'.length ∧ C.length = C'.length
  · have hbA : blockLen 128 A = blockLen 128 A' := by unfold blockLen; rw [hlen.1]
    have hbC : blockLen 128 C = blockLen 128 C' := by unfold blockLen; rw [hlen.2]
    have hT : TT A C ≠ TT A' C' := by
      intro h
      apply hne
      unfold TT at h
      rw [hlen.1, hlen.2, hbA, hbC] at h
      have h3 := List.append_cancel_right (List.append_cancel_right
        (List.append_cancel_right h))
      obtain ⟨h4, h5⟩ := List.append_inj h3 (by simp [zeros, hlen.1, hbA])
      rw [Prod.mk.injEq]
      exact ⟨List.append_cancel_right h4, h5⟩
    have hX : Xg A C ≠ Xg A' C' := by
      intro h; apply hT; rw [← hf1, ← hf2, h]
    have : ∃ i, ∃ (h1 : i < (Xg A C).length) (h2 : i < (Xg A' C').length),
        (Xg A C)[i] ≠ (Xg A' C')[i] := by
      by_contra hcon
      apply hX
      apply List.ext_getElem (by rw [hl1, hl2, hbA, hbC])
      intro i h1 h2
      by_contra hn
      exact hcon ⟨i, h1, h2, hn⟩
    obtain ⟨i, h1, h2, hi⟩ := this
    intro h0
    have hk := congrArg (fun p => p.coeff ((Xg A C).length - i)) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [coeff_Qg _ _ _ _ _ _ (by omega), coeff_Pl' _ _ h1] at hk
    have e : (Xg A C).length - i = (Xg A' C').length - i := by rw [hl1, hl2, hbA, hbC]
    rw [e, coeff_Pl' _ _ h2] at hk
    exact nz_pair _ _ (hc1 _ (List.getElem_mem h1)) (hc2 _ (List.getElem_mem h2)) hi hk
  · intro h0
    have hk := congrArg (fun p => p.coeff 1) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [coeff_Qg _ _ _ _ _ _ le_rfl] at hk
    have a1 := coeff_Pl' (Xg A C) (blockLen 128 A + blockLen 128 C) (by omega)
    have a2 := coeff_Pl' (Xg A' C') (blockLen 128 A' + blockLen 128 C') (by omega)
    have e1 : (Xg A C).length - (blockLen 128 A + blockLen 128 C) = 1 := by omega
    have e2 : (Xg A' C').length - (blockLen 128 A' + blockLen 128 C') = 1 := by omega
    rw [e1] at a1
    rw [e2] at a2
    rw [a1, a2] at hk
    have l1 := Xg_last A C
    have l2 := Xg_last A' C'
    simp only [l1, l2] at hk
    refine nz_pair _ _ (by simp [length_str]) (by simp [length_str]) ?_ hk
    intro he
    apply hlen
    have h64 : ∀ n n' : ℕ, n < 2 ^ 64 → n' < 2 ^ 64 → str 64 n = str 64 n' → n = n' := by
      intro n n' hn hn' h
      have := congrArg int h
      rw [int_str, int_str, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at this
      exact this
    obtain ⟨s1, s2⟩ := List.append_inj he (by simp [length_str])
    exact ⟨h64 _ _ (len_lt_of_le _ hA) (len_lt_of_le _ hA') s1,
      h64 _ _ (len_lt_of_le _ hC) (len_lt_of_le _ hC') s2⟩

/-- The root bound for pairs. -/
theorem root_bound_gen (A C A' C' : Bits) (ℓA : ℕ)
    (hA : A.length ≤ 2 ^ 64 - 1) (hC : C.length ≤ 2 ^ 64 - 1)
    (hA' : A'.length ≤ 2 ^ 64 - 1) (hC' : C'.length ≤ 2 ^ 64 - 1)
    (hne : (A, C) ≠ (A', C'))
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA) (hℓ' : blockLen 128 A' + blockLen 128 C' ≤ ℓA)
    (c : Block) :
    {L : Block | ghash L A C ^^^ ghash L A' C' ^^^ c = 0}.ncard ≤ ℓA + 1 := by
  classical
  set S : Set Block := {L : Block | ghash L A C ^^^ ghash L A' C' ^^^ c = 0} with hS
  have hQ0 := Qg_ne_zero A C A' C' hA hC hA' hC' hne c
  have himg : φ '' S ⊆ ↑(Qg A C A' C' c).roots.toFinset := by
    rintro _ ⟨L, hL, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
      Polynomial.IsRoot.def]
    have h1 : φ (ghash L A C ^^^ ghash L A' C' ^^^ c) = 0 := by
      have : ghash L A C ^^^ ghash L A' C' ^^^ c = 0 := hL
      rw [this, φ_zero]
    rw [φ_xor, φ_xor, φ_ghash_gen, φ_ghash_gen] at h1
    unfold Qg
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    exact h1
  have hinj : Set.InjOn φ S := fun a _ b _ h => φ_inj a b h
  calc S.ncard = (φ '' S).ncard := hinj.ncard_image.symm
    _ ≤ (↑(Qg A C A' C' c).roots.toFinset : Set K).ncard :=
        Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = (Qg A C A' C' c).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (Qg A C A' C' c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Qg A C A' C' c).natDegree := Polynomial.card_roots' _
    _ ≤ ℓA + 1 := natDegree_Qg A C A' C' ℓA hℓ hℓ' c

theorem ghash_axu (τ : ℕ) (hτ : τ ≤ 128) (A C A' C' : Bits) (ℓA : ℕ)
    (hA : A.length ≤ 2 ^ 64 - 1) (hC : C.length ≤ 2 ^ 64 - 1)
    (hA' : A'.length ≤ 2 ^ 64 - 1) (hC' : C'.length ≤ 2 ^ 64 - 1)
    (hne : (A, C) ≠ (A', C'))
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA) (hℓ' : blockLen 128 A' + blockLen 128 C' ≤ ℓA)
    (v : Bits) :
    {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard * 2 ^ τ ≤
      (ℓA + 1) * 2 ^ 128 := by
  classical
  by_cases hv : v.length = τ
  · set W : Set Block := {w : Block | msb τ w.toBits = v} with hW
    have hWc := card_msb τ hτ v hv
    have hWfin : W.Finite := Set.toFinite W
    let S : Block → Set Block := fun c => {L : Block | ghash L A C ^^^ ghash L A' C' ^^^ c = 0}
    have hsub : {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v} ⊆
        ↑(hWfin.toFinset.biUnion fun c => (Set.toFinite (S c)).toFinset) := by
      intro L hL
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨ghash L A C ^^^ ghash L A' C', ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset]; exact hL
      · rw [Set.Finite.mem_toFinset]
        show ghash L A C ^^^ ghash L A' C' ^^^ (ghash L A C ^^^ ghash L A' C') = 0
        exact BitVec.xor_self
    have hcard : {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard ≤
        2 ^ (128 - τ) * (ℓA + 1) := by
      calc {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard
          ≤ (hWfin.toFinset.biUnion fun c => (Set.toFinite (S c)).toFinset).card := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub
        _ ≤ ∑ c ∈ hWfin.toFinset, ((Set.toFinite (S c)).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ hWfin.toFinset, (ℓA + 1) := by
            apply Finset.sum_le_sum
            intro c _
            rw [← Set.ncard_eq_toFinset_card]
            exact root_bound_gen A C A' C' ℓA hA hC hA' hC' hne hℓ hℓ' c
        _ = W.ncard * (ℓA + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hWfin]
        _ = 2 ^ (128 - τ) * (ℓA + 1) := by rw [hWc]
    calc {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard * 2 ^ τ
        ≤ 2 ^ (128 - τ) * (ℓA + 1) * 2 ^ τ := Nat.mul_le_mul_right _ hcard
      _ = (ℓA + 1) * 2 ^ 128 := by
          have : (2 : ℕ) ^ 128 = 2 ^ (128 - τ) * 2 ^ τ := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
  · have : {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v} = ∅ := by
      ext L
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hv
      rw [← h]
      simp [msb, length_toBits]
      omega
    rw [this]; simp

end PartU
end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias ghash_axu := IOM.C4.PartU.ghash_axu

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
/-! ## PartS -/
theorem gcmEnc_eq_encReply (τ : ℕ) (E : Block → Block) (N A M : Bits) (hN : N.length = 96) :
    gcmEnc τ E N A M =
      encReply τ (E 0) (E (ctr96 N)) ((counterPts N (blockLen 128 M)).map E) A M := by
  have h0 : initCounter (E 0) N = ctr96 N := by
    unfold initCounter ctr96; rw [if_pos hN]
  have h1 : ctr E (ctr96 N) (blockLen 128 M) = (counterPts N (blockLen 128 M)).map E := by
    unfold ctr counterPts; rw [List.map_map]; rfl
  unfold gcmEnc encReply
  simp only [h0, h1]

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
/-! ## PartS: bookkeeping and the permutation world -/
alias gcmEnc_eq_encReply := IOM.C4.PartS.gcmEnc_eq_encReply

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
theorem gcmDec_ne_none_iff (τ : ℕ) (E : Block → Block) (N A C T : Bits) (hN : N.length = 96) :
    gcmDec τ E N A C T ≠ none ↔ decValid τ (E 0) (E (ctr96 N)) N A C T = true := by
  have h0 : initCounter (E 0) N = ctr96 N := by
    unfold initCounter ctr96; rw [if_pos hN]
  unfold gcmDec decValid
  simp only [h0]
  by_cases hd : (1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2))
  · have hd' : ¬ ¬ (1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2)) := not_not.mpr hd
    rw [if_neg hd']
    by_cases hT : T = msb τ (E (ctr96 N) ^^^ ghash (E 0) A C).toBits
    · have : ¬ (T ≠ msb τ (E (ctr96 N) ^^^ ghash (E 0) A C).toBits) := not_not.mpr hT
      rw [if_neg this]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff, decide_eq_true_eq]
      exact ⟨hd, hT⟩
    · rw [if_pos hT]
      simp only [ne_eq, not_true_eq_false, false_iff, decide_eq_true_eq, not_and]
      intro _ h; exact hT h
  · rw [if_pos hd]
    simp only [ne_eq, not_true_eq_false, false_iff, decide_eq_true_eq, not_and]
    intro h; exact absurd h hd

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias gcmDec_ne_none_iff := IOM.C4.PartS.gcmDec_ne_none_iff

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
/-! ### Good and its reply-irrelevance -/
theorem getElem_fst_irrel (h : Hist) (x : AuthQuery) (r r' : AuthReply) (i : ℕ)
    (hi : i < (h ++ [(x, r)]).length) (hi' : i < (h ++ [(x, r')]).length) :
    (h ++ [(x, r)])[i].1 = (h ++ [(x, r')])[i].1 := by
  simp only [List.getElem_append]
  split_ifs with hh
  · rfl
  · simp

theorem getElem_irrel (h : Hist) (x : AuthQuery) (r r' : AuthReply) (i : ℕ)
    (hi : i < (h ++ [(x, r)]).length) (hi' : i < (h ++ [(x, r')]).length) (hl : i < h.length) :
    (h ++ [(x, r)])[i] = (h ++ [(x, r')])[i] := by
  simp only [List.getElem_append_left hl]

theorem ok_reply_irrel (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) (r r' : AuthReply)
    (hg : AuthTranscriptOk τ q q' σ ℓN ℓA (h ++ [(x, r)])) :
    AuthTranscriptOk τ q q' σ ℓN ℓA (h ++ [(x, r')]) := by
  unfold AuthTranscriptOk at hg ⊢
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hg ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_⟩
  intro i j hi hj hij N A M C T h1 h2
  have hi0 : i < h.length := by
    simp only [List.length_append, List.length_singleton] at hj
    omega
  have hi1 : i < (h ++ [(x, r)]).length := by simp only [List.length_append, List.length_singleton]; omega
  have hj1 : j < (h ++ [(x, r)]).length := by
    simp only [List.length_append, List.length_singleton] at hj ⊢; omega
  have e1 := getElem_irrel h x r r' i hi1 hi hi0
  have e2 := getElem_fst_irrel h x r r' j hj1 hj
  have := a10 i j (by omega) (by omega) hij N A M C T (by rw [e1]; exact h1) (by rw [e1]; exact h2)
  rw [← e2]; exact this

theorem good_reply_irrel (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) (r r' : AuthReply)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(x, r)])) :
    Good τ q q' σ ℓN ℓA (h ++ [(x, r')]) := by
  refine ⟨ok_reply_irrel τ q q' σ ℓN ℓA h x r r' hg.1, ?_⟩
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | hz
  · exact hg.2 z (List.mem_append_left _ hz)
  · have := hg.2 (x, r) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [hz]; exact this

theorem good_enc_reply (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : Bits × Bits × Bits) (y : Bits × Bits)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(.inl x, .inr none)])) :
    Good τ q q' σ ℓN ℓA (h ++ [(.inl x, .inl y)]) :=
  good_reply_irrel τ q q' σ ℓN ℓA h _ _ _ hg

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias good_enc_reply := IOM.C4.PartS.good_enc_reply

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
theorem ok_append_left (τ q q' σ ℓN ℓA : ℕ) (h l : Hist)
    (hg : AuthTranscriptOk τ q q' σ ℓN ℓA (h ++ l)) :
    AuthTranscriptOk τ q q' σ ℓN ℓA h := by
  unfold AuthTranscriptOk at hg ⊢
  simp only [List.filterMap_append, List.length_append, List.map_append, List.sum_append,
    List.mem_append, List.nodup_append] at hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  refine ⟨by omega, by omega, by omega, fun x hx => a4 x (Or.inl hx), fun y hy => a5 y (Or.inl hy),
    a6.1, fun x hx => a7 x (Or.inl hx), fun y hy => a8 y (Or.inl hy), a9.1, ?_⟩
  intro i j hi hj hij N A M C T h1 h2
  have := a10 i j (by omega) (by omega) hij N A M C T (by simpa [List.getElem_append_left hi] using h1)
    (by simpa [List.getElem_append_left hi] using h2)
  simpa [List.getElem_append_left hj] using this

theorem good_append_left (τ q q' σ ℓN ℓA : ℕ) (h l : Hist) (hg : Good τ q q' σ ℓN ℓA (h ++ l)) :
    Good τ q q' σ ℓN ℓA h :=
  ⟨ok_append_left τ q q' σ ℓN ℓA h l hg.1, fun z hz => hg.2 z (List.mem_append_left _ hz)⟩

theorem mem_encRecs (h : Hist) (e : Bits × Bits × Bits × Bits × Bits) (he : e ∈ encRecs h) :
    ((Sum.inl (e.1, e.2.1, e.2.2.1) : AuthQuery),
      (Sum.inl (e.2.2.2.1, e.2.2.2.2) : AuthReply)) ∈ h := by
  induction h with
  | nil => simp [encRecs] at he
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp only [encRecs, List.mem_cons] at he
        rcases he with he | he
        · subst he; simp
        · exact List.mem_cons_of_mem _ (ih he)
      · simp only [encRecs] at he
        exact List.mem_cons_of_mem _ (ih he)
    · simp only [encRecs] at he
      exact List.mem_cons_of_mem _ (ih he)

theorem encRecs_sublist (h : Hist) :
    ((encRecs h).map fun e => (e.1, e.2.1, e.2.2.1)).Sublist
      (h.filterMap fun z => z.1.getLeft?) := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp only [encRecs, List.map_cons, List.filterMap_cons]
        simpa using ih
      · simp only [encRecs, List.filterMap_cons]
        simpa using ih.cons _
    · simp only [encRecs, List.filterMap_cons]
      simpa using ih

theorem good_encRecs (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (hg : Good τ q q' σ ℓN ℓA h) :
    ((encRecs h).map Prod.fst).Nodup ∧
      ∀ e ∈ encRecs h, e.1.length = 96 ∧ ValidEncInput e.1 e.2.1 e.2.2.1 ∧
        blockLen 128 e.2.1 + blockLen 128 e.2.2.1 ≤ ℓA := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, h96⟩ := hg
  have hs := encRecs_sublist h
  constructor
  · have hn : ((encRecs h).map fun e => (e.1, e.2.1, e.2.2.1)).map Prod.fst |>.Nodup :=
      (a6).sublist (hs.map Prod.fst)
    simpa [List.map_map, Function.comp_def] using hn
  · intro e he
    have hm := mem_encRecs h e he
    have hmem := hs.subset (List.mem_map_of_mem (f := fun e : Bits × Bits × Bits × Bits × Bits => (e.1, e.2.1, e.2.2.1)) he)
    refine ⟨?_, ?_, ?_⟩
    · have := h96 _ hm
      simpa using this
    · exact a7 (e.1, e.2.1, e.2.2.1) hmem
    · exact (a4 (e.1, e.2.1, e.2.2.1) hmem).2

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias good_encRecs := IOM.C4.PartS.good_encRecs

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
theorem good_dec (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (y : Bits × Bits × Bits × Bits)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(.inr y, .inr none)])) :
    y.1.length = 96 ∧ blockLen 128 y.2.1 + blockLen 128 y.2.2.1 ≤ ℓA ∧
      ∀ e ∈ encRecs h, (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2) ≠ y := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, h96⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · have := h96 (.inr y, .inr none) (List.mem_append_right _ (List.mem_singleton_self _))
    simpa using this
  · have hy : y ∈ (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).filterMap
        (fun z => z.1.getRight?) := by
      simp [List.filterMap_append]
    exact (a5 y hy).2
  · intro e he heq
    have hm := mem_encRecs h e he
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
    have hi' : i < (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).length := by
      simp only [List.length_append]; omega
    have hj' : h.length < (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have := a10 i h.length hi' hj' (by simpa using hi)
      e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
      (by rw [List.getElem_append_left hi, hie]) (by rw [List.getElem_append_left hi, hie])
    apply this
    simp [heq]

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias good_dec := IOM.C4.PartS.good_dec

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
/-! ### sim_queries_le -/
theorem good_nil (τ q q' σ ℓN ℓA : ℕ) : Good τ q q' σ ℓN ℓA [] := by
  refine ⟨?_, by simp⟩
  unfold AuthTranscriptOk
  simp

/-- The budget used by a history. -/
def cost (h : Hist) : ℕ :=
  ((h.filterMap fun z => z.1.getLeft?).map fun x => blockLen 128 x.2.2).sum +
    (h.filterMap fun z => z.1.getLeft?).length + (h.filterMap fun z => z.1.getRight?).length

theorem cost_le (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (hg : Good τ q q' σ ℓN ℓA h) :
    cost h ≤ σ + q + q' := by
  obtain ⟨⟨a1, a2, a3, _⟩, _⟩ := hg
  unfold cost
  omega

theorem cost_snoc_inl (h : Hist) (N A M : Bits) (r : AuthReply) :
    cost (h ++ [(Sum.inl (N, A, M), r)]) = cost h + blockLen 128 M + 1 := by
  unfold cost
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Sum.getLeft?_inl,
    Sum.getRight?_inl, List.map_append, List.sum_append, List.length_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem cost_snoc_inr (h : Hist) (y : Bits × Bits × Bits × Bits) (r : AuthReply) :
    cost (h ++ [(Sum.inr y, r)]) = cost h + 1 := by
  unfold cost
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Sum.getLeft?_inr,
    Sum.getRight?_inr, List.map_append, List.sum_append, List.length_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem queryList_paths (K : ℕ) (xs : List Block) (k : List Block → OracleAdv Block Block)
    (b0 : List (Block × Block))
    (hk : ∀ ys b', ys.length = xs.length → b'.length = b0.length + xs.length →
      OracleAdv.AllPaths (fun _ _ => True) (fun b => b.length ≤ K) b' (k ys)) :
    OracleAdv.AllPaths (fun _ _ => True) (fun b => b.length ≤ K) b0 (queryList xs k) := by
  induction xs generalizing b0 k with
  | nil => exact hk [] b0 rfl (by simp)
  | cons x xs ih =>
    simp only [queryList, OracleAdv.AllPaths]
    intro r _
    apply ih
    intro ys b' hys hb'
    apply hk (r :: ys) b' (by simp [hys])
    simp only [List.length_append, List.length_singleton] at hb'
    simp only [List.length_cons]
    omega

theorem sim_paths (τ q q' σ ℓN ℓA : ℕ) (L : Block) (K : ℕ) (A : AuthAdv) :
    ∀ (h : Hist) (b0 : List (Block × Block)), Good τ q q' σ ℓN ℓA h →
      b0.length + (σ + q + q') ≤ K + cost h →
      OracleAdv.AllPaths (fun _ _ => True) (fun b => b.length ≤ K) b0
        (sim τ q q' σ ℓN ℓA L A h) := by
  induction A with
  | ret b =>
    intro h b0 hg hb
    have := cost_le τ q q' σ ℓN ℓA h hg
    simp only [sim, OracleAdv.AllPaths]
    omega
  | sample p k ih =>
    intro h b0 hg hb
    simp only [sim, OracleAdv.AllPaths]
    intro i _
    exact ih i h b0 hg hb
  | query x k ih =>
    intro h b0 hg hb
    have hc := cost_le τ q q' σ ℓN ℓA h hg
    rw [sim.eq_def]
    dsimp only
    by_cases hguard : Guard τ q q' σ ℓN ℓA h x
    · rw [if_pos hguard]
      rcases x with ⟨N, A, M⟩ | y
      · apply queryList_paths
        intro ys b' hys hb'
        have hg' := good_reply_irrel τ q q' σ ℓN ℓA h _ _
          (Sum.inl (encReply τ L (ys.headD 0) ys.tail A M)) hguard
        apply ih _ _ _ hg'
        rw [cost_snoc_inl]
        have hl : (ctr96 N :: counterPts N (blockLen 128 M)).length = blockLen 128 M + 1 := by
          simp [counterPts]
        omega
      · simp only [OracleAdv.AllPaths]
        intro r _
        have hg' := good_reply_irrel τ q q' σ ℓN ℓA h _ _ (Sum.inr none) hguard
        have hc' := cost_le τ q q' σ ℓN ℓA _ hg'
        have hcs := cost_snoc_inr h y (Sum.inr none)
        split_ifs with hv
        · simp only [OracleAdv.AllPaths]
          simp only [List.length_append, List.length_singleton]
          omega
        · apply ih _ _ _ hg'
          simp only [List.length_append, List.length_singleton]
          omega
    · rw [if_neg hguard]
      simp only [OracleAdv.AllPaths]
      have := cost_le τ q q' σ ℓN ℓA h hg
      omega

theorem sim_queries_le (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    (simAdv τ q q' σ ℓN ℓA A).AllPaths (fun _ _ => True) (fun h => h.length ≤ 1 + σ + q + q') [] := by
  simp only [simAdv, OracleAdv.AllPaths]
  intro r _
  apply sim_paths τ q q' σ ℓN ℓA r _ A [] _ (good_nil τ q q' σ ℓN ℓA)
  simp [cost]
  omega

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias sim_queries_le := IOM.C4.PartS.sim_queries_le

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartS
open IOM IOM.C4
/-! ### advAuth_le_sim -/
theorem run_ret (O : Block → PMF Block) (b : Bool) :
    (OracleAdv.ret b : OracleAdv Block Block).run O = PMF.pure b := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem run_query (f : Block → Block) (x : Block) (k : Block → OracleAdv Block Block) :
    (OracleAdv.query x k).run (fun y => PMF.pure (f y)) =
      (k (f x)).run (fun y => PMF.pure (f y)) := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map, PMF.pure_bind]

theorem run_sample (O : Block → PMF Block) (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    (OracleAdv.sample p k).run O = p.bind fun i => (k i).run O := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.map_bind]

theorem run_queryList (f : Block → Block) (xs : List Block) (k : List Block → OracleAdv Block Block) :
    (queryList xs k).run (fun y => PMF.pure (f y)) = (k (xs.map f)).run (fun y => PMF.pure (f y)) := by
  induction xs generalizing k with
  | nil => simp [queryList]
  | cons x xs ih =>
    simp only [queryList, run_query, ih, List.map_cons]

theorem sim_sample (τ q q' σ ℓN ℓA : ℕ) (L : Block) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    sim τ q q' σ ℓN ℓA L (.sample p k) h = .sample p fun i => sim τ q q' σ ℓN ℓA L (k i) h := by
  rw [sim.eq_def]

theorem sim_enc (τ q q' σ ℓN ℓA : ℕ) (L : Block) (N A M : Bits) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    sim τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      queryList (ctr96 N :: counterPts N (blockLen 128 M)) fun vs =>
        sim τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [sim.eq_def]
  dsimp only
  rw [if_pos hg]

theorem sim_dec (τ q q' σ ℓN ℓA : ℕ) (L : Block) (N A C T : Bits) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    sim τ q q' σ ℓN ℓA L (.query (.inr (N, A, C, T)) k) h =
      .query (ctr96 N) fun e0 =>
        if decValid τ L e0 N A C T then .ret true
        else sim τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [sim.eq_def]
  dsimp only
  rw [if_pos hg]

theorem forged_stays (τ : ℕ) (E : Block → Block) (A : AuthAdv) :
    ∀ s : AuthState, s.forged = true →
      ∀ z ∈ (A.runState (authOracle τ E) s).support, z.2.forged = true := by
  induction A with
  | ret b =>
    intro s hs z hz
    simp only [OracleAdv.runState, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; exact hs
  | sample p k ih =>
    intro s hs z hz
    simp only [OracleAdv.runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    exact ih i s hs z hi
  | query x k ih =>
    intro s hs z hz
    simp only [OracleAdv.runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨rs, hrs, hz⟩ := hz
    have hf : rs.2.forged = true := by
      rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
      · simp only [authOracle, PMF.support_pure, Set.mem_singleton_iff] at hrs
        rw [hrs]; exact hs
      · simp only [authOracle, PMF.support_pure, Set.mem_singleton_iff] at hrs
        rw [hrs]; simp [hs]
    exact ih rs.1 rs.2 hf z hz

theorem forged_one (τ : ℕ) (E : Block → Block) (A : AuthAdv) (s : AuthState) (hs : s.forged = true) :
    (A.runState (authOracle τ E) s).toOuterMeasure {z | z.2.forged = true} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro z hz
  exact forged_stays τ E A s hs z hz

theorem allPathsDet_and (O : AuthQuery → AuthReply) (Q1 Q2 : Hist → Prop) (A : AuthAdv) :
    ∀ h : Hist, OracleAdv.AllPathsDet O Q1 h A → OracleAdv.AllPathsDet O Q2 h A →
      OracleAdv.AllPathsDet O (fun h' => Q1 h' ∧ Q2 h') h A := by
  induction A with
  | ret b => intro h h1 h2; exact ⟨h1, h2⟩
  | query x k ih => intro h h1 h2; exact ih _ _ h1 h2
  | sample p k ih => intro h h1 h2 i hi; exact ih i h (h1 i hi) (h2 i hi)

theorem allPathsDet_exists (O : AuthQuery → AuthReply) (Q : Hist → Prop) (A : AuthAdv) :
    ∀ h : Hist, OracleAdv.AllPathsDet O Q h A → ∃ l, Q (h ++ l) := by
  induction A with
  | ret b => intro h h1; exact ⟨[], by simpa [OracleAdv.AllPathsDet] using h1⟩
  | query x k ih =>
    intro h h1
    obtain ⟨l, hl⟩ := ih _ (h ++ [(x, O x)]) h1
    exact ⟨(x, O x) :: l, by simpa using hl⟩
  | sample p k ih =>
    intro h h1
    obtain ⟨i, hi⟩ := p.support_nonempty
    exact ih i h (h1 i hi)

theorem guard_of_reach (τ q q' σ ℓN ℓA : ℕ) (P : Block → Block) (x : AuthQuery)
    (k : AuthReply → AuthAdv) (h : Hist)
    (hr : OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA) h (.query x k)) :
    Guard τ q q' σ ℓN ℓA h x := by
  have h1 : OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA)
      (h ++ [(x, authReply τ P x)]) (k (authReply τ P x)) := hr
  obtain ⟨l, hl⟩ := allPathsDet_exists _ _ _ _ h1
  have h2 := good_append_left τ q q' σ ℓN ℓA _ l hl
  exact good_reply_irrel τ q q' σ ℓN ℓA h x _ _ h2

theorem encRecs_append (h l : Hist) : encRecs (h ++ l) = encRecs h ++ encRecs l := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp [encRecs, ih]
      · simp [encRecs, ih]
    · simp [encRecs, ih]

theorem main_aux (τ q q' σ ℓN ℓA : ℕ) (P : Equiv.Perm Block) (A : AuthAdv) :
    ∀ (h : Hist) (s : AuthState), s.forged = false →
      s.returned = (encRecs h).map (fun e => (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2)) →
      OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA) h A →
      (A.runState (authOracle τ P) s).toOuterMeasure {z | z.2.forged = true} ≤
        ((sim τ q q' σ ℓN ℓA (P 0) A h).run fun x => PMF.pure (P x)) true := by
  induction A with
  | ret b =>
    intro h s hf hr hreach
    simp only [OracleAdv.runState]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hf]
  | sample p k ih =>
    intro h s hf hr hreach
    rw [OracleAdv.runState, PMF.toOuterMeasure_bind_apply, sim_sample, run_sample, PMF.bind_apply]
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases hi : i ∈ p.support
    · exact mul_le_mul' le_rfl (ih i h s hf hr (hreach i hi))
    · have : p i = 0 := by
        by_contra hne
        exact hi (PMF.mem_support_iff _ _ |>.mpr hne)
      simp [this]
  | query x k ih =>
    intro h s hf hr hreach
    have hg : Guard τ q q' σ ℓN ℓA h x := guard_of_reach τ q q' σ ℓN ℓA P x k h hreach
    rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
    · have h96 : N.length = 96 := by
        have := hg.2 (.inl (N, A, M), .inr none) (List.mem_append_right _ (List.mem_singleton_self _))
        simpa using this
      rw [sim_enc τ q q' σ ℓN ℓA (P 0) N A M k h hg, run_queryList]
      simp only [List.map_cons, List.headD_cons, List.tail_cons]
      rw [← gcmEnc_eq_encReply τ P N A M h96]
      simp only [OracleAdv.runState, authOracle, PMF.pure_bind]
      have hg' : Good τ q q' σ ℓN ℓA (h ++ [(Sum.inl (N, A, M), Sum.inl (gcmEnc τ P N A M))]) :=
        good_reply_irrel τ q q' σ ℓN ℓA h _ _ _ hg
      refine ih _ _ _ hf ?_ hreach
      rw [encRecs_append, hr]
      simp [encRecs]
    · have hgd := good_dec τ q q' σ ℓN ℓA h (N, A, C, T) hg
      obtain ⟨h96, _, hnt⟩ := hgd
      simp only at h96
      rw [sim_dec τ q q' σ ℓN ℓA (P 0) N A C T k h hg, run_query]
      have hreach' : OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA)
          (h ++ [(Sum.inr (N, A, C, T), Sum.inr (gcmDec τ P N A C T))])
          (k (Sum.inr (gcmDec τ P N A C T))) := hreach
      simp only [OracleAdv.runState, authOracle, PMF.pure_bind]
      by_cases hv : decValid τ (P 0) (P (ctr96 N)) N A C T = true
      · rw [if_pos hv, run_ret, PMF.pure_apply_self]
        have hz : gcmDec τ P N A C T ≠ none := (gcmDec_ne_none_iff τ P N A C T h96).mpr hv
        have hnm : (N, A, C, T) ∉ s.returned := by
          rw [hr]
          intro hm
          obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
          exact hnt e he heq
        have hforged : (s.forged || ((gcmDec τ (⇑P) N A C T).isSome &&
            !decide ((N, A, C, T) ∈ s.returned))) = true := by
          have : (gcmDec τ (⇑P) N A C T).isSome = true := by
            cases hh : gcmDec τ (⇑P) N A C T
            · exact absurd hh hz
            · rfl
          simp [this, hnm]
        rw [forged_one τ P _ _ hforged]
      · have hz : gcmDec τ P N A C T = none := by
          by_contra hne
          exact hv ((gcmDec_ne_none_iff τ P N A C T h96).mp hne)
        rw [if_neg hv]
        rw [hz] at hreach' ⊢
        have := ih (Sum.inr none) (h ++ [(Sum.inr (N, A, C, T), Sum.inr none)])
          { s with forged := s.forged || ((none : Option Bits).isSome &&
            !decide ((N, A, C, T) ∈ s.returned)) } (by simp [hf]) ?_ hreach'
        · exact this
        · rw [encRecs_append]
          simp [encRecs, hr]

theorem advAuth_le_sim (τ : ℕ) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) (h96 : AuthNonces96 τ A) :
    advAuth τ randPerm A ≤
      prOne ((PMF.uniformOfFintype (Equiv.Perm Block)).bind fun π =>
        (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (π x)) := by
  unfold advAuth randPerm prOne
  rw [PMF.bind_map]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro π
  apply mul_le_mul' le_rfl
  have hreach := allPathsDet_and _ _ _ A [] (hA π) (h96 π)
  have := main_aux τ q q' σ ℓN ℓA π A [] ⟨[], false⟩ rfl (by simp [encRecs]) hreach
  simpa [simAdv, run_query] using this

end IOM.C4.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
alias advAuth_le_sim := IOM.C4.PartS.advAuth_le_sim

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartK1
open IOM IOM.C4
/-! ## Assumed stubs (proved by other parts) -/
theorem length_toBits (x : Block) : x.toBits.length = 128 := by
  unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

theorem toBits_xor (x y : Block) : (x ^^^ y).toBits = xorBits x.toBits y.toBits := by
  apply List.ext_getElem
  · rw [length_toBits, length_xorBits, length_toBits, length_toBits]; simp
  · intro i h1 h2
    simp only [xorBits, List.getElem_zipWith, getElem_toBits, BitVec.getMsbD_xor]

theorem msb_xor (τ : ℕ) (u w : Block) :
    xorBits (msb τ u.toBits) (msb τ w.toBits) = msb τ (u ^^^ w).toBits := by
  unfold msb xorBits
  rw [toBits_xor]
  unfold xorBits
  rw [List.take_zipWith]

theorem xor_cancel (a g g' : Block) : (a ^^^ (g ^^^ g')) ^^^ g' = a ^^^ g := by
  ext i
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases g[i] <;> cases g'[i] <;> rfl

theorem xor_xor_cancel (x g g' : Block) : (x ^^^ g) ^^^ (x ^^^ g') = g ^^^ g' := by
  ext i
  simp only [BitVec.getElem_xor]
  cases x[i] <;> cases g[i] <;> cases g'[i] <;> rfl

theorem xor_self_cancel (a d : Block) : (a ^^^ d) ^^^ d = a := by
  ext i
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases d[i] <;> rfl

/-! ### points -/
theorem ctr96_inj (N N' : Bits) (h : N.length = 96) (h' : N'.length = 96)
    (e : ctr96 N = ctr96 N') : N = N' := by
  have := pt_inj N N' h h' 0 0 (by norm_num) (by norm_num) (by simpa using e)
  exact this.1

theorem ctr96_ne_zero (N : Bits) (h : N.length = 96) : ctr96 N ≠ 0 := by
  simpa using pt_ne_zero N h 0 (by norm_num)

theorem mem_counterPts (N : Bits) (m : ℕ) (y : Block) :
    y ∈ counterPts N m ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ y = inc^[j] (ctr96 N) := by
  unfold counterPts
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩

theorem blockLen_le (M : Bits) (h : M.length ≤ 128 * (2 ^ 32 - 2)) :
    blockLen 128 M ≤ 2 ^ 32 - 2 := by
  unfold blockLen
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
  have h' : M.length ≤ 549755813632 := by norm_num at h; omega
  have : (M.length : ℚ) ≤ 549755813632 := by exact_mod_cast h'
  norm_num; linarith

theorem cp_ne_zero (N : Bits) (hN : N.length = 96) (m : ℕ) (hm : m ≤ 2 ^ 32 - 2) (y : Block)
    (hy : y ∈ counterPts N m) : y ≠ 0 := by
  obtain ⟨j, h1, h2, rfl⟩ := (mem_counterPts N m y).1 hy
  exact pt_ne_zero N hN j (by omega)

theorem cp_ne_ctr96 (N : Bits) (hN : N.length = 96) (m : ℕ) (hm : m ≤ 2 ^ 32 - 2) (y : Block)
    (hy : y ∈ counterPts N m) (N' : Bits) (hN' : N'.length = 96) : y ≠ ctr96 N' := by
  obtain ⟨j, h1, h2, rfl⟩ := (mem_counterPts N m y).1 hy
  intro h
  have := pt_inj N N' hN hN' j 0 (by omega) (by norm_num) (by simpa using h)
  omega

/-! ### membership in `Sset` -/
def KS (F : Block → Block) (e : Bits × Bits × Bits × Bits × Bits) : Prop :=
  xorBits e.2.2.1 (msb e.2.2.1.length
    (((counterPts e.1 (blockLen 128 e.2.2.1)).map F).map Block.toBits).flatten) = e.2.2.2.1

def TG (τ : ℕ) (L x : Block) (e : Bits × Bits × Bits × Bits × Bits) : Prop :=
  msb τ (x ^^^ ghash L e.2.1 e.2.2.2.1).toBits = e.2.2.2.2

def InS (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits)) (F : Block → Block) : Prop :=
  ∀ e ∈ R, KS F e ∧ TG τ (F 0) (F (ctr96 e.1)) e

theorem mem_Sset (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits))
    (hR96 : ∀ e ∈ R, e.1.length = 96) (F : Block → Block) :
    F ∈ Sset τ R ↔ InS τ R F := by
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, InS]
  refine forall₂_congr fun e he => ?_
  rw [gcmEnc_eq_encReply τ F e.1 e.2.1 e.2.2.1 (hR96 e he)]
  simp only [encReply, Prod.ext_iff, KS, TG]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1] at h2; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1]; exact h2⟩

theorem KS_congr (F G : Block → Block) (e : Bits × Bits × Bits × Bits × Bits)
    (h : ∀ y ∈ counterPts e.1 (blockLen 128 e.2.2.1), F y = G y) : KS F e ↔ KS G e := by
  unfold KS
  rw [List.map_congr_left h]

theorem update_mem (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits))
    (x : Block) (hx0 : x ≠ 0) (hxe : ∀ e ∈ R, x ≠ ctr96 e.1)
    (hxc : ∀ e ∈ R, x ∉ counterPts e.1 (blockLen 128 e.2.2.1))
    (F : Block → Block) (hF : InS τ R F) (v : Block) :
    InS τ R (Function.update F x v) := by
  intro e he
  obtain ⟨k, t⟩ := hF e he
  refine ⟨?_, ?_⟩
  · refine (KS_congr _ F e ?_).2 k
    intro y hy
    have : y ≠ x := fun h => hxc e he (h ▸ hy)
    simp [Function.update_apply, this]
  · unfold TG at t ⊢
    have h1 : Function.update F x v 0 = F 0 := by
      rw [Function.update_apply, if_neg hx0.symm]
    have h2 : Function.update F x v (ctr96 e.1) = F (ctr96 e.1) := by
      rw [Function.update_apply, if_neg (hxe e he).symm]
    rw [h1, h2]; exact t

/-! ### the fresh case -/
theorem decValid_len (τ : ℕ) (hτ : τ ≤ 128) (L e0 : Block) (N A C T : Bits)
    (h : decValid τ L e0 N A C T = true) : T.length = τ := by
  unfold decValid at h
  rw [decide_eq_true_iff] at h
  rw [h.2]
  simp [msb, length_toBits, hτ]

theorem block_card : Fintype.card Block = 2 ^ 128 := (FinEnum.card_eq_fintypeCard).symm.trans (FinEnum.card_bitVec 128)

theorem fresh_count (τ : ℕ) (hτ : τ ≤ 128) (R : List (Bits × Bits × Bits × Bits × Bits))
    (S : Finset (Block → Block)) (hS : ∀ F, F ∈ S ↔ InS τ R F)
    (x : Block) (hx0 : x ≠ 0) (hxe : ∀ e ∈ R, x ≠ ctr96 e.1)
    (hxc : ∀ e ∈ R, x ∉ counterPts e.1 (blockLen 128 e.2.2.1))
    (N A C T : Bits) (hT : T.length = τ) :
    (S.filter fun F => decValid τ (F 0) (F x) N A C T = true).card * 2 ^ τ ≤ S.card := by
  have hsum : ∀ s : Finset (Block → Block), s.card =
      ∑ b : Block → Block, (s.filter fun F => Function.update F x 0 = b).card := by
    intro s
    rw [Finset.card_eq_sum_card_fiberwise (f := fun F => Function.update F x 0)
      (t := Finset.univ) (fun F _ => Finset.mem_univ _)]
  rw [hsum (S.filter fun F => decValid τ (F 0) (F x) N A C T = true), hsum S, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : (S.filter fun F => Function.update F x 0 = b).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hb
    have : ((S.filter fun F => decValid τ (F 0) (F x) N A C T = true).filter
        fun F => Function.update F x 0 = b) = ∅ := by
      rw [Finset.filter_filter, Finset.eq_empty_iff_forall_notMem]
      intro F hF
      rw [Finset.mem_filter] at hF
      have : F ∈ S.filter fun F => Function.update F x 0 = b :=
        Finset.mem_filter.2 ⟨hF.1, hF.2.2⟩
      rw [hb] at this; simp at this
    rw [this]; simp
  obtain ⟨F0, hF0⟩ := hb
  rw [Finset.mem_filter] at hF0
  obtain ⟨hF0S, hF0b⟩ := hF0
  have hb' : Function.update b x 0 = b := by rw [← hF0b, Function.update_idem]
  -- lower bound on the fibre of S
  have hS2 : 2 ^ 128 ≤ (S.filter fun F => Function.update F x 0 = b).card := by
    rw [← block_card, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun v => Function.update b x v)
    · intro v _
      have hmem : InS τ R (Function.update b x v) := by
        rw [← hF0b, Function.update_idem]
        exact update_mem τ R x hx0 hxe hxc F0 ((hS F0).1 hF0S) v
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hS _).2 hmem, ?_⟩)
      show Function.update (Function.update b x v) x 0 = b
      rw [Function.update_idem]; exact hb'
    · intro v _ v' _ h
      have := congrFun h x
      simpa using this
  -- upper bound on the valid part
  have hg0 : ∀ F : Block → Block, Function.update F x 0 = b → F 0 = b 0 := by
    intro F hF
    rw [← hF, Function.update_apply, if_neg hx0.symm]
  have hcard : (Finset.univ.filter fun v : Block =>
      msb τ (v ^^^ ghash (b 0) A C).toBits = T).card = 2 ^ (128 - τ) := by
    have h := card_msb τ hτ T hT
    rw [Set.ncard_eq_toFinset_card'] at h
    simp only [Set.toFinset_setOf] at h
    rw [← h]
    apply Finset.card_nbij' (fun v => v ^^^ ghash (b 0) A C) (fun w => w ^^^ ghash (b 0) A C)
    · intro v hv; simpa using hv
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
      rw [xor_self_cancel]; exact hw
    · intro v _; exact xor_self_cancel v _
    · intro w _; exact xor_self_cancel w _
  have hV : ((S.filter fun F => decValid τ (F 0) (F x) N A C T = true).filter
      fun F => Function.update F x 0 = b).card ≤ 2 ^ (128 - τ) := by
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun F => F x)
    · intro F hF
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_univ,
        true_and] at hF ⊢
      obtain ⟨⟨_, hv⟩, hFb⟩ := hF
      unfold decValid at hv
      rw [decide_eq_true_iff] at hv
      rw [← hg0 F hFb]
      exact hv.2.symm
    · intro F hF F' hF' h
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq] at hF hF'
      funext y
      by_cases hy : y = x
      · subst hy; exact h
      · have := congrFun (hF.2.trans hF'.2.symm) y
        simpa [Function.update_apply, hy] using this
  calc _ ≤ 2 ^ (128 - τ) * 2 ^ τ := Nat.mul_le_mul_right _ hV
    _ = 2 ^ 128 := by rw [← pow_add, Nat.sub_add_cancel hτ]
    _ ≤ _ := hS2

/-! ### the same-nonce case -/
noncomputable def Dsh (R : List (Bits × Bits × Bits × Bits × Bits)) (L L' y : Block) : Block :=
  if h : ∃ e, e ∈ R ∧ ctr96 e.1 = y then
    ghash L h.choose.2.1 h.choose.2.2.2.1 ^^^ ghash L' h.choose.2.1 h.choose.2.2.2.1
  else 0

theorem Dsh_at (R : List (Bits × Bits × Bits × Bits × Bits))
    (hR96 : ∀ e ∈ R, e.1.length = 96) (hRn : (R.map Prod.fst).Nodup)
    (L L' : Block) (e : Bits × Bits × Bits × Bits × Bits) (he : e ∈ R) :
    Dsh R L L' (ctr96 e.1) = ghash L e.2.1 e.2.2.2.1 ^^^ ghash L' e.2.1 e.2.2.2.1 := by
  have h : ∃ e', e' ∈ R ∧ ctr96 e'.1 = ctr96 e.1 := ⟨e, he, rfl⟩
  unfold Dsh
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have : h.choose = e :=
    List.inj_on_of_nodup_map hRn h1 he (ctr96_inj _ _ (hR96 _ h1) (hR96 _ he) h2)
  rw [this]

theorem Dsh_off (R : List (Bits × Bits × Bits × Bits × Bits)) (L L' y : Block)
    (hy : ∀ e ∈ R, y ≠ ctr96 e.1) : Dsh R L L' y = 0 := by
  unfold Dsh
  rw [dif_neg]
  rintro ⟨e, he, h⟩
  exact hy e he h.symm

theorem Dsh_symm (R : List (Bits × Bits × Bits × Bits × Bits)) (L L' y : Block) :
    Dsh R L L' y = Dsh R L' L y := by
  unfold Dsh
  split_ifs
  · exact BitVec.xor_comm _ _
  · rfl

noncomputable def Phi (R : List (Bits × Bits × Bits × Bits × Bits)) (L L' : Block)
    (F : Block → Block) : Block → Block :=
  fun y => if y = 0 then L' else F y ^^^ Dsh R L L' y

theorem Phi_mem (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits))
    (hR96 : ∀ e ∈ R, e.1.length = 96) (hRv : ∀ e ∈ R, ValidEncInput e.1 e.2.1 e.2.2.1)
    (hRn : (R.map Prod.fst).Nodup) (L L' : Block) (F : Block → Block) (hF : InS τ R F)
    (hL : F 0 = L) : InS τ R (Phi R L L' F) ∧ Phi R L L' F 0 = L' := by
  have h0 : Phi R L L' F 0 = L' := by simp [Phi]
  refine ⟨?_, h0⟩
  intro e he
  obtain ⟨k, t⟩ := hF e he
  have hm : blockLen 128 e.2.2.1 ≤ 2 ^ 32 - 2 := blockLen_le _ (hRv e he).2.2
  refine ⟨?_, ?_⟩
  · refine (KS_congr _ F e ?_).2 k
    intro y hy
    have hy0 := cp_ne_zero e.1 (hR96 e he) _ hm y hy
    have hyd : Dsh R L L' y = 0 := Dsh_off R L L' y fun e' he' =>
      cp_ne_ctr96 e.1 (hR96 e he) _ hm y hy e'.1 (hR96 e' he')
    simp only [Phi]
    rw [if_neg hy0, hyd]
    ext i; simp
  · unfold TG at t ⊢
    rw [h0]
    have hx0 : ctr96 e.1 ≠ 0 := ctr96_ne_zero _ (hR96 e he)
    have : Phi R L L' F (ctr96 e.1) = F (ctr96 e.1) ^^^
        (ghash L e.2.1 e.2.2.2.1 ^^^ ghash L' e.2.1 e.2.2.2.1) := by
      simp only [Phi]
      rw [if_neg hx0, Dsh_at R hR96 hRn L L' e he]
    rw [this, xor_cancel, ← t, hL]

theorem Phi_inv (R : List (Bits × Bits × Bits × Bits × Bits)) (L L' : Block) (F : Block → Block)
    (hL : F 0 = L) : Phi R L' L (Phi R L L' F) = F := by
  funext y
  by_cases hy : y = 0
  · subst hy; simp only [Phi, if_true]; exact hL.symm
  · simp only [Phi, if_neg hy]
    rw [Dsh_symm R L' L y, xor_self_cancel]

theorem SL_card (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits))
    (hR96 : ∀ e ∈ R, e.1.length = 96) (hRv : ∀ e ∈ R, ValidEncInput e.1 e.2.1 e.2.2.1)
    (hRn : (R.map Prod.fst).Nodup) (S : Finset (Block → Block))
    (hS : ∀ F, F ∈ S ↔ InS τ R F) (L L' : Block) :
    (S.filter fun F => F 0 = L).card = (S.filter fun F => F 0 = L').card := by
  apply Finset.card_nbij' (Phi R L L') (Phi R L' L)
  · intro F hF
    have hF' := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    have := Phi_mem τ R hR96 hRv hRn L L' F ((hS F).1 hF'.1) hF'.2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hS _).2 this.1, this.2⟩)
  · intro F hF
    have hF' := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    have := Phi_mem τ R hR96 hRv hRn L' L F ((hS F).1 hF'.1) hF'.2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hS _).2 this.1, this.2⟩)
  · intro F hF
    have hF' := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    exact Phi_inv R L L' F hF'.2
  · intro F hF
    have hF' := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    exact Phi_inv R L' L F hF'.2

theorem same_count (τ : ℕ) (hτ : τ ≤ 128) (ℓA : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits))
    (hR96 : ∀ e ∈ R, e.1.length = 96) (hRv : ∀ e ∈ R, ValidEncInput e.1 e.2.1 e.2.2.1)
    (hRn : (R.map Prod.fst).Nodup) (S : Finset (Block → Block))
    (hS : ∀ F, F ∈ S ↔ InS τ R F)
    (hRℓ : ∀ e ∈ R, blockLen 128 e.2.1 + blockLen 128 e.2.2.1 ≤ ℓA)
    (N A C T : Bits) (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA)
    (hnt : ∀ e ∈ R, (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2) ≠ (N, A, C, T))
    (e : Bits × Bits × Bits × Bits × Bits) (he : e ∈ R) (heN : e.1 = N) :
    ((S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true).card) * 2 ^ τ ≤
      (ℓA + 1) * S.card := by
  by_cases hV0 : (S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true) = ∅
  · rw [hV0]; simp
  obtain ⟨F1, hF1⟩ := Finset.nonempty_iff_ne_empty.2 hV0
  rw [Finset.mem_filter] at hF1
  obtain ⟨hF1S, hF1v⟩ := hF1
  have hF1S' := (hS F1).1 hF1S
  have hdom : (1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2)) := by
    unfold decValid at hF1v
    rw [decide_eq_true_iff] at hF1v
    exact hF1v.1
  -- facts on the record e
  obtain ⟨hKe, hTe⟩ := hF1S' e he
  have hCe : e.2.2.2.1.length ≤ e.2.2.1.length := by
    rw [← hKe]; unfold KS at *; rw [length_xorBits]; exact Nat.min_le_left _ _
  have hvE := hRv e he
  have hCe' : e.2.2.2.1.length ≤ 2 ^ 64 - 1 := by
    have := hvE.2.2; omega
  have hAe : e.2.1.length ≤ 2 ^ 64 - 1 := hvE.2.1
  have hd1 : T = msb τ (F1 (ctr96 N) ^^^ ghash (F1 0) A C).toBits := by
    unfold decValid at hF1v
    rw [decide_eq_true_iff] at hF1v
    exact hF1v.2
  have hTe' : msb τ (F1 (ctr96 N) ^^^ ghash (F1 0) e.2.1 e.2.2.2.1).toBits = e.2.2.2.2 := by
    rw [← heN]; exact hTe
  by_cases hAC : (A, C) = (e.2.1, e.2.2.2.1)
  · exfalso
    obtain ⟨hA1, hC1⟩ := Prod.ext_iff.1 hAC
    simp only at hA1 hC1
    have hT1 : T = e.2.2.2.2 := by rw [hd1, ← hTe', hA1, hC1]
    exact hnt e he (Prod.ext heN (Prod.ext hA1.symm (Prod.ext hC1.symm hT1.symm)))
  set v := xorBits T e.2.2.2.2 with hv
  set cond : Block → Prop := fun L => msb τ (ghash L A C ^^^ ghash L e.2.1 e.2.2.2.1).toBits = v
    with hcond
  have hsubset : (S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true) ⊆ S.filter (fun F => cond (F 0)) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    obtain ⟨hFS, hFv⟩ := hF
    rw [Finset.mem_filter]
    refine ⟨hFS, ?_⟩
    have hFS' := (hS F).1 hFS
    obtain ⟨_, ht⟩ := hFS' e he
    unfold TG at ht
    unfold decValid at hFv
    rw [decide_eq_true_iff] at hFv
    have hd := hFv.2
    rw [← heN] at hd
    show msb τ (ghash (F 0) A C ^^^ ghash (F 0) e.2.1 e.2.2.2.1).toBits = xorBits T e.2.2.2.2
    rw [hd, ← ht, msb_xor, xor_xor_cancel]
  have hC64 : C.length ≤ 2 ^ 64 - 1 := by
    have := hdom.2.2.2; norm_num at this ⊢; omega
  have hRℓC : blockLen 128 e.2.1 + blockLen 128 e.2.2.2.1 ≤ ℓA := by
    have h1 := hRℓ e he
    have h2 : blockLen 128 e.2.2.2.1 ≤ blockLen 128 e.2.2.1 := by
      unfold blockLen
      apply Nat.ceil_mono
      exact div_le_div_of_nonneg_right (by exact_mod_cast hCe) (by norm_num)
    omega
  have hax := ghash_axu τ hτ A C e.2.1 e.2.2.2.1 ℓA hdom.2.2.1 hC64 hAe hCe' hAC hℓ
    hRℓC v
  set cF := Finset.univ.filter cond with hcF
  have hcF_card : cF.card * 2 ^ τ ≤ (ℓA + 1) * 2 ^ 128 := by
    have : {L : Block | cond L}.ncard = cF.card := by
      rw [Set.ncard_eq_toFinset_card']; simp [hcF]
    rw [← this]; exact hax
  have hSL := SL_card τ R hR96 hRv hRn S hS
  obtain ⟨c, hc⟩ : ∃ c, c = (S.filter fun F => F 0 = 0).card := ⟨_, rfl⟩
  have hSL' : ∀ L : Block, (S.filter fun F => F 0 = L).card = c := fun L => (hSL L 0).trans hc.symm
  have hSc : S.card = 2 ^ 128 * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun F => F 0) (t := Finset.univ)
      (fun F _ => Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun L _ => hSL' L)]
    simp [block_card]
  have hWc : (S.filter (fun F => cond (F 0))).card = cF.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun F => F 0) (t := cF)
      (fun F hF => by
        have hF' := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
        exact Finset.mem_coe.2 (by rw [hcF, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hF'.2⟩))]
    rw [Finset.sum_congr rfl (g := fun _ => c)]
    · simp
    · intro L hL
      rw [hcF, Finset.mem_filter] at hL
      have : ((S.filter (fun F => cond (F 0))).filter fun F => F 0 = L) =
          S.filter fun F => F 0 = L := by
        ext F
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hL.2⟩, h3⟩
      rw [this]; exact hSL' L
  calc (S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true).card * 2 ^ τ ≤ (S.filter (fun F => cond (F 0))).card * 2 ^ τ :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsubset)
    _ = (cF.card * 2 ^ τ) * c := by rw [hWc]; ring
    _ ≤ ((ℓA + 1) * 2 ^ 128) * c := Nat.mul_le_mul_right _ hcF_card
    _ = (ℓA + 1) * S.card := by rw [hSc]; ring

theorem key_count (τ : ℕ) (hτ : τ ≤ 128) (ℓA : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits))
    (hR96 : ∀ e ∈ R, e.1.length = 96) (hRv : ∀ e ∈ R, ValidEncInput e.1 e.2.1 e.2.2.1)
    (hRℓ : ∀ e ∈ R, blockLen 128 e.2.1 + blockLen 128 e.2.2.1 ≤ ℓA)
    (hRn : (R.map Prod.fst).Nodup)
    (N A C T : Bits) (hN : N.length = 96)
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA)
    (hnt : ∀ e ∈ R, (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2) ≠ (N, A, C, T)) :
    (((Sset τ R).filter fun F => gcmDec τ F N A C T ≠ none).card : ℝ) * 2 ^ τ ≤
      (ℓA + 1) * (Sset τ R).card := by
  have hS := mem_Sset τ R hR96
  generalize Sset τ R = S at hS ⊢
  have hfil : S.filter (fun F => gcmDec τ F N A C T ≠ none) =
      S.filter (fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true) :=
    Finset.filter_congr fun F _ => gcmDec_ne_none_iff τ F N A C T hN
  rw [hfil]
  suffices h : (S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true).card *
      2 ^ τ ≤ (ℓA + 1) * S.card by exact_mod_cast h
  by_cases hV0 : (S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true) = ∅
  · rw [hV0]; simp
  obtain ⟨F1, hF1⟩ := Finset.nonempty_iff_ne_empty.2 hV0
  rw [Finset.mem_filter] at hF1
  have hT : T.length = τ := decValid_len τ hτ _ _ N A C T hF1.2
  by_cases hsame : ∃ e ∈ R, e.1 = N
  · obtain ⟨e, he, heN⟩ := hsame
    exact same_count τ hτ ℓA R hR96 hRv hRn S hS hRℓ N A C T hℓ hnt e he heN
  · push Not at hsame
    have hx0 : ctr96 N ≠ 0 := ctr96_ne_zero N hN
    have hxe : ∀ e ∈ R, ctr96 N ≠ ctr96 e.1 := fun e he h =>
      hsame e he (ctr96_inj _ _ hN (hR96 e he) h).symm
    have hxc : ∀ e ∈ R, ctr96 N ∉ counterPts e.1 (blockLen 128 e.2.2.1) := fun e he h =>
      cp_ne_ctr96 e.1 (hR96 e he) _ (blockLen_le _ (hRv e he).2.2) _ h N hN rfl
    have := fresh_count τ hτ R S hS (ctr96 N) hx0 hxe hxc N A C T hT
    calc _ ≤ S.card := this
      _ ≤ (ℓA + 1) * S.card := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

end IOM.C4.PartK1
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
/-! ## PartK1: counting -/
alias key_count := IOM.C4.PartK1.key_count

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4.PartK2
open IOM IOM.C4
theorem run_ret (O : Block → PMF Block) (b : Bool) :
    (OracleAdv.ret b : OracleAdv Block Block).run O = PMF.pure b := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem run_query (f : Block → Block) (x : Block) (k : Block → OracleAdv Block Block) :
    (OracleAdv.query x k).run (fun y => PMF.pure (f y)) =
      (k (f x)).run (fun y => PMF.pure (f y)) := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map, PMF.pure_bind]

theorem run_sample (O : Block → PMF Block) (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    (OracleAdv.sample p k).run O = p.bind fun i => (k i).run O := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.map_bind]

theorem run_queryList (f : Block → Block) (xs : List Block) (k : List Block → OracleAdv Block Block) :
    (queryList xs k).run (fun y => PMF.pure (f y)) = (k (xs.map f)).run (fun y => PMF.pure (f y)) := by
  induction xs generalizing k with
  | nil => simp [queryList]
  | cons x xs ih =>
    simp only [queryList, run_query, ih, List.map_cons]

theorem sim_sample (τ q q' σ ℓN ℓA : ℕ) (L : Block) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    sim τ q q' σ ℓN ℓA L (.sample p k) h = .sample p fun i => sim τ q q' σ ℓN ℓA L (k i) h := by
  rw [sim.eq_def]

theorem sim_ret (τ q q' σ ℓN ℓA : ℕ) (L : Block) (b : Bool) (h : Hist) :
    sim τ q q' σ ℓN ℓA L (.ret b) h = .ret false := by
  rw [sim.eq_def]

theorem sim_enc (τ q q' σ ℓN ℓA : ℕ) (L : Block) (N A M : Bits) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    sim τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      queryList (ctr96 N :: counterPts N (blockLen 128 M)) fun vs =>
        sim τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [sim.eq_def]
  dsimp only
  rw [if_pos hg]

theorem sim_dec (τ q q' σ ℓN ℓA : ℕ) (L : Block) (N A C T : Bits) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    sim τ q q' σ ℓN ℓA L (.query (.inr (N, A, C, T)) k) h =
      .query (ctr96 N) fun e0 =>
        if decValid τ L e0 N A C T then .ret true
        else sim τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [sim.eq_def]
  dsimp only
  rw [if_pos hg]

theorem sim_noguard (τ q q' σ ℓN ℓA : ℕ) (L : Block) (x : AuthQuery) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : ¬ Guard τ q q' σ ℓN ℓA h x) :
    sim τ q q' σ ℓN ℓA L (.query x k) h = .ret false := by
  rw [sim.eq_def]
  dsimp only
  rw [if_neg hg]

theorem encRecs_append (h l : Hist) : encRecs (h ++ l) = encRecs h ++ encRecs l := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp [encRecs, ih]
      · simp [encRecs, ih]
    · simp [encRecs, ih]

/-- Number of decryption queries of a history. -/
def decs (h : Hist) : ℕ := (h.filterMap fun z => z.1.getRight?).length

theorem decs_inl (h : Hist) (x : Bits × Bits × Bits) (r : AuthReply) :
    decs (h ++ [(.inl x, r)]) = decs h := by
  simp [decs, List.filterMap_append]

theorem decs_inr (h : Hist) (x : Bits × Bits × Bits × Bits) (r : AuthReply) :
    decs (h ++ [(.inr x, r)]) = decs h + 1 := by
  simp [decs, List.filterMap_append]

theorem decs_le (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (hg : Good τ q q' σ ℓN ℓA h) : decs h ≤ q' := by
  obtain ⟨⟨_, a2, _⟩, _⟩ := hg
  exact a2

theorem encRecs_inl (h : Hist) (N A M : Bits) (y : Bits × Bits) :
    encRecs (h ++ [(.inl (N, A, M), .inl y)]) = encRecs h ++ [(N, A, M, y.1, y.2)] := by
  rw [encRecs_append]
  simp [encRecs]

theorem encRecs_inr (h : Hist) (x : Bits × Bits × Bits × Bits) :
    encRecs (h ++ [(.inr x, .inr none)]) = encRecs h := by
  rw [encRecs_append]
  simp [encRecs]

/-- Acceptance probability of the simulation against the deterministic oracle `F`. -/
noncomputable def G (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) (h : Hist) (F : Block → Block) : ENNReal :=
  ((sim τ q q' σ ℓN ℓA (F 0) A h).run fun x => PMF.pure (F x)) true

theorem G_ret (τ q q' σ ℓN ℓA : ℕ) (b : Bool) (h : Hist) (F : Block → Block) :
    G τ q q' σ ℓN ℓA (.ret b) h F = 0 := by
  unfold G
  rw [sim_ret, run_ret]
  simp

theorem G_sample (τ q q' σ ℓN ℓA : ℕ) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist)
    (F : Block → Block) :
    G τ q q' σ ℓN ℓA (.sample p k) h F = ∑' i, p i * G τ q q' σ ℓN ℓA (k i) h F := by
  unfold G
  rw [sim_sample, run_sample]
  rfl

theorem G_noguard (τ q q' σ ℓN ℓA : ℕ) (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (F : Block → Block) (hg : ¬ Guard τ q q' σ ℓN ℓA h x) :
    G τ q q' σ ℓN ℓA (.query x k) h F = 0 := by
  unfold G
  rw [sim_noguard τ q q' σ ℓN ℓA (F 0) x k h hg, run_ret]
  simp

theorem G_enc (τ q q' σ ℓN ℓA : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (F : Block → Block) (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hN : N.length = 96) :
    G τ q q' σ ℓN ℓA (.query (.inl (N, A, M)) k) h F =
      G τ q q' σ ℓN ℓA (k (.inl (gcmEnc τ F N A M)))
        (h ++ [(.inl (N, A, M), .inl (gcmEnc τ F N A M))]) F := by
  unfold G
  rw [sim_enc τ q q' σ ℓN ℓA (F 0) N A M k h hg, run_queryList]
  simp only [List.map_cons, List.headD_cons, List.tail_cons]
  rw [← gcmEnc_eq_encReply τ F N A M hN]

theorem G_dec (τ q q' σ ℓN ℓA : ℕ) (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (F : Block → Block) (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    G τ q q' σ ℓN ℓA (.query (.inr (N, A, C, T)) k) h F =
      if decValid τ (F 0) (F (ctr96 N)) N A C T = true then 1 else
        G τ q q' σ ℓN ℓA (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) F := by
  unfold G
  rw [sim_dec τ q q' σ ℓN ℓA (F 0) N A C T k h hg, run_query]
  split_ifs with h1 <;> first | (rw [run_ret]; simp) | rfl

theorem enc_len96 (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (N A M : Bits)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) : N.length = 96 := by
  have := hg.2 (.inl (N, A, M), .inr none) (List.mem_append_right _ (List.mem_singleton_self _))
  simpa using this

theorem mem_Sset_iff (τ : ℕ) (R : List (Bits × Bits × Bits × Bits × Bits)) (F : Block → Block) :
    F ∈ Sset τ R ↔ ∀ e ∈ R, gcmEnc τ F e.1 e.2.1 e.2.2.1 = (e.2.2.2.1, e.2.2.2.2) := by
  simp [Sset]

theorem main (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    ∀ h : Hist, Good τ q q' σ ℓN ℓA h →
      ∑ F ∈ Sset τ (encRecs h), G τ q q' σ ℓN ℓA A h F ≤
        ((q' - decs h : ℕ) : ENNReal) * ENNReal.ofReal (((ℓA : ℝ) + 1) / 2 ^ τ) *
          ((Sset τ (encRecs h)).card : ENNReal) := by
  induction A with
  | ret b =>
    intro h hg
    rw [Finset.sum_congr rfl (fun F _ => G_ret τ q q' σ ℓN ℓA b h F)]
    simp only [Finset.sum_const_zero]
    exact bot_le
  | sample p k ih =>
    intro h hg
    simp only [G_sample]
    have ih' := fun i => ih i h hg
    generalize Sset τ (encRecs h) = S at ih' ⊢
    calc ∑ F ∈ S, ∑' i, p i * G τ q q' σ ℓN ℓA (k i) h F
        = ∑' i, ∑ F ∈ S, p i * G τ q q' σ ℓN ℓA (k i) h F :=
          (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
      _ = ∑' i, p i * ∑ F ∈ S, G τ q q' σ ℓN ℓA (k i) h F := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑' i, p i * (((q' - decs h : ℕ) : ENNReal) * ENNReal.ofReal (((ℓA : ℝ) + 1) / 2 ^ τ) *
          (S.card : ENNReal)) :=
          ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ih' i)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query x k ih =>
    intro h hg
    rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
    · by_cases hgd : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))
      · have hN := enc_len96 τ q q' σ ℓN ℓA h N A M hgd
        rw [Finset.sum_congr rfl (fun F _ => G_enc τ q q' σ ℓN ℓA N A M k h F hgd hN)]
        generalize hS : Sset τ (encRecs h) = S
        have hSm : ∀ F, F ∈ S ↔ ∀ e ∈ encRecs h,
            gcmEnc τ F e.1 e.2.1 e.2.2.1 = (e.2.2.2.1, e.2.2.2.2) := by
          intro F; rw [← hS]; exact mem_Sset_iff τ _ F
        set g : (Block → Block) → Bits × Bits := fun F => gcmEnc τ F N A M with hg'
        have hmaps : ∀ F ∈ S, g F ∈ S.image g := fun F hF => Finset.mem_image_of_mem g hF
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hcard := Finset.card_eq_sum_card_fiberwise hmaps
        have hdec : ∀ y : Bits × Bits, decs (h ++ [(.inl (N, A, M), .inl y)]) = decs h :=
          fun y => decs_inl h _ _
        have key : ∀ y ∈ S.image g,
            ∑ F ∈ S.filter (fun F => g F = y), G τ q q' σ ℓN ℓA (k (.inl (g F)))
              (h ++ [(.inl (N, A, M), .inl (g F))]) F ≤
            ((q' - decs h : ℕ) : ENNReal) * ENNReal.ofReal (((ℓA : ℝ) + 1) / 2 ^ τ) *
              ((S.filter (fun F => g F = y)).card : ENNReal) := by
          intro y _
          have e : S.filter (fun F => g F = y) =
              Sset τ (encRecs (h ++ [(.inl (N, A, M), .inl y)])) := by
            ext F
            rw [Finset.mem_filter, mem_Sset_iff, encRecs_inl, hSm]
            simp only [List.mem_append, List.mem_singleton, hg']
            constructor
            · rintro ⟨h1, h2⟩ e he
              rcases he with he | he
              · exact h1 e he
              · subst he; simp [h2]
            · intro h1
              refine ⟨fun e he => h1 e (Or.inl he), ?_⟩
              have := h1 (N, A, M, y.1, y.2) (Or.inr rfl)
              simpa using this
          rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2])]
          rw [e]
          have := ih (.inl y) (h ++ [(.inl (N, A, M), .inl y)])
            (good_enc_reply τ q q' σ ℓN ℓA h (N, A, M) y hgd)
          rw [hdec] at this
          exact this
        refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, ← Nat.cast_sum, ← hcard]
      · simp only [G_noguard τ q q' σ ℓN ℓA _ k h _ hgd, Finset.sum_const_zero]
        exact bot_le
    · by_cases hgd : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))
      · obtain ⟨hN, hℓ, hnt⟩ := good_dec τ q q' σ ℓN ℓA h _ hgd
        obtain ⟨hnd, hrec⟩ := good_encRecs τ q q' σ ℓN ℓA h hg
        have hdecs : decs h + 1 ≤ q' := by
          have := decs_le τ q q' σ ℓN ℓA _ hgd
          rw [decs_inr] at this
          exact this
        have hkc := key_count τ hτ ℓA (encRecs h) (fun e he => (hrec e he).1)
          (fun e he => (hrec e he).2.1) (fun e he => (hrec e he).2.2) hnd N A C T hN hℓ hnt
        have hgd' : Good τ q q' σ ℓN ℓA (h ++ [((Sum.inr (N, A, C, T) : AuthQuery), (Sum.inr none : AuthReply))]) := hgd
        have ih' := ih (.inr none) _ hgd'
        rw [encRecs_inr, decs_inr] at ih'
        rw [Finset.sum_congr rfl (fun F _ => G_dec τ q q' σ ℓN ℓA N A C T k h F hgd)]
        generalize hS : Sset τ (encRecs h) = S at hkc ih' ⊢
        have hv : (S.filter fun F => gcmDec τ F N A C T ≠ none) =
            S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true :=
          Finset.filter_congr fun F _ => gcmDec_ne_none_iff τ F N A C T hN
        rw [hv] at hkc
        set c : ENNReal := ENNReal.ofReal (((ℓA : ℝ) + 1) / 2 ^ τ) with hc
        have hcard : ((S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true).card :
            ENNReal) ≤ c * (S.card : ENNReal) := by
          have h2 : (((S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true).card : ℕ) : ℝ)
              ≤ ((ℓA : ℝ) + 1) / 2 ^ τ * (S.card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            exact hkc
          have h3 := ENNReal.ofReal_le_ofReal h2
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast] at h3
          exact h3
        calc ∑ F ∈ S, (if decValid τ (F 0) (F (ctr96 N)) N A C T = true then (1 : ENNReal) else
              G τ q q' σ ℓN ℓA (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) F)
            ≤ ∑ F ∈ S, ((if decValid τ (F 0) (F (ctr96 N)) N A C T = true then (1 : ENNReal) else 0) +
              G τ q q' σ ℓN ℓA (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) F) := by
              refine Finset.sum_le_sum fun F _ => ?_
              split_ifs <;> simp
          _ = ((S.filter fun F => decValid τ (F 0) (F (ctr96 N)) N A C T = true).card : ENNReal) +
              ∑ F ∈ S, G τ q q' σ ℓN ℓA (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) F := by
              rw [Finset.sum_add_distrib, Finset.sum_boole]
          _ ≤ c * (S.card : ENNReal) + ((q' - (decs h + 1) : ℕ) : ENNReal) * c * (S.card : ENNReal) :=
              add_le_add hcard ih'
          _ = ((q' - decs h : ℕ) : ENNReal) * c * (S.card : ENNReal) := by
              have : q' - decs h = (q' - (decs h + 1)) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one]
              ring
      · simp only [G_noguard τ q q' σ ℓN ℓA _ k h _ hgd, Finset.sum_const_zero]
        exact bot_le

theorem sim_prob_le (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    prOne (randFunc.bind fun F => (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (F x)) ≤
      q' * (ℓA + 1) / 2 ^ τ := by
  have hm := main τ hτ q q' σ ℓN ℓA A [] (by
    refine ⟨?_, by simp⟩
    unfold AuthTranscriptOk
    simp)
  have hS : Sset τ (encRecs []) = Finset.univ := by
    ext F; simp [Sset, encRecs]
  rw [hS] at hm
  simp only [decs, List.filterMap_nil, List.length_nil, Nat.sub_zero] at hm
  have hq : ∀ F : Block → Block,
      ((simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (F x)) true =
        G τ q q' σ ℓN ℓA A [] F := by
    intro F
    unfold simAdv G
    rw [run_query]
  have hcpos : (0 : ℝ) ≤ ((ℓA : ℝ) + 1) / 2 ^ τ := by positivity
  have hne : (Fintype.card (Block → Block) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnt : (Fintype.card (Block → Block) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hb : ((randFunc.bind fun F => (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (F x)) true) ≤
      ENNReal.ofReal ((q' : ℝ) * (ℓA + 1) / 2 ^ τ) := by
    rw [PMF.bind_apply, tsum_fintype]
    simp only [hq, randFunc, PMF.uniformOfFintype_apply]
    rw [← Finset.mul_sum]
    calc (Fintype.card (Block → Block) : ENNReal)⁻¹ * ∑ F : Block → Block, G τ q q' σ ℓN ℓA A [] F
        ≤ (Fintype.card (Block → Block) : ENNReal)⁻¹ *
          (((q' : ℕ) : ENNReal) * ENNReal.ofReal (((ℓA : ℝ) + 1) / 2 ^ τ) *
            (Finset.univ : Finset (Block → Block)).card) := mul_le_mul' le_rfl hm
      _ = ENNReal.ofReal ((q' : ℝ) * (ℓA + 1) / 2 ^ τ) := by
        rw [Finset.card_univ, mul_comm, mul_assoc, ENNReal.mul_inv_cancel hne hnt, mul_one,
          mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  unfold prOne
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

end IOM.C4.PartK2
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.C4
open IOM
/-! ## PartK2: the random-function world -/
alias sim_prob_le := IOM.C4.PartK2.sim_prob_le

/-! ## Assembly -/
theorem cor4_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) (h96 : AuthNonces96 τ A) :
    advAuth τ randPerm A ≤ 0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by
  have h1 := advAuth_le_sim τ q q' σ ℓN ℓA A hA h96
  have h2 := switching_lemma 128 (by norm_num) (1 + σ + q + q') (simAdv τ q q' σ ℓN ℓA A)
    (sim_queries_le τ q q' σ ℓN ℓA A)
  have h3 := sim_prob_le τ hτ.2 q q' σ ℓN ℓA A
  have h4 := abs_le.mp h2
  have h5 : prOne ((PMF.uniformOfFintype (BitVec 128 → BitVec 128)).bind fun ρ =>
      (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (ρ x)) =
      prOne (randFunc.bind fun F => (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (F x)) := rfl
  rw [h5] at h4
  have h6 : ((1 + σ + q + q' : ℕ) : ℝ) * (((1 + σ + q + q' : ℕ) : ℝ) - 1) / 2 ^ (128 + 1) ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 := by
    push_cast
    have hp : (0 : ℝ) < 2 ^ 128 := by positivity
    rw [div_le_div_iff₀ (by positivity) hp]
    have : (0 : ℝ) ≤ (σ : ℝ) + q + q' := by positivity
    nlinarith [this, sq_nonneg ((σ : ℝ) + q + q')]
  linarith [h4.1, h4.2]

end IOM.C4
end

section
set_option maxRecDepth 100000
open scoped Classical
open IOM
open IOM.C4
open IOM
theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) (h96 : AuthNonces96 τ A) :
    advAuth τ randPerm A ≤ 0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by
  exact IOM.C4.cor4_dev τ hτ q q' σ ℓN ℓA A hA h96
end
