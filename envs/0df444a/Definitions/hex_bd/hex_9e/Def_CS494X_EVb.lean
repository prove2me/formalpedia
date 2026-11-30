-- Prove2me | Definitions.hex_bd.hex_9e.Def_CS494X_EVb
-- name    : CS494X_EVb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:12.980751+00:00
-- url     : https://prove2.me/theorems/bd9e7bf2-c663-4977-821b-078b8fdd9d56
-- title:
--   Catalytic sorting machine library, part EVb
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

import Definitions.hex_0c.hex_2a.Def_CS494X_EVa

section
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494S
namespace EVC
open EV
def bs (f : ℕ → Bool) (K : ℕ) : ℕ := ∑ j ∈ Finset.range K, (f j).toNat * 2 ^ j
theorem bs_succ (f : ℕ → Bool) (K : ℕ) : bs f (K + 1) = bs f K + (f K).toNat * 2 ^ K := by
  simp [bs, Finset.sum_range_succ]
theorem bs_lt (f : ℕ → Bool) (K : ℕ) : bs f K < 2 ^ K := by
  induction K with
  | zero => simp [bs]
  | succ K ih =>
    rw [bs_succ, pow_succ]
    have : (f K).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem bs_testBit (f : ℕ → Bool) (K t : ℕ) :
    (bs f K).testBit t = (decide (t < K) && f t) := by
  induction K with
  | zero => simp [bs]
  | succ K ih =>
    rw [bs_succ, mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bs_lt f K)]
    split_ifs with h
    · rw [ih]; simp [h, show t < K + 1 by omega]
    · rcases Nat.lt_or_ge t (K + 1) with h2 | h2
      · have : t = K := by omega
        subst this
        cases f t <;> simp
      · have h3 : t - K ≠ 0 := by omega
        cases hb : f K <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem bs_congr (f g : ℕ → Bool) (K : ℕ) (h : ∀ j < K, f j = g j) : bs f K = bs g K := by
  unfold bs
  exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.1 hj)])
theorem rdBits_eq (l : List Bool) (a K : ℕ) : rdBits l a K = bs (fun j => l.getD (a + j) false) K :=
  rfl
theorem rdBits_lt (l : List Bool) (a K : ℕ) : rdBits l a K < 2 ^ K := bs_lt _ _
theorem rdBits_testBit (l : List Bool) (a K t : ℕ) :
    (rdBits l a K).testBit t = (decide (t < K) && l.getD (a + t) false) := bs_testBit _ _ _
theorem rdBits_congr (l l' : List Bool) (a K : ℕ)
    (h : ∀ j < K, l'.getD (a + j) false = l.getD (a + j) false) : rdBits l' a K = rdBits l a K :=
  bs_congr _ _ _ h
theorem wrBits_length (l : List Bool) (a K v : ℕ) : (wrBits l a K v).length = l.length := by
  simp [wrBits]
theorem wrBits_getD (l : List Bool) (a K v p : ℕ) :
    (wrBits l a K v).getD p false =
      if p < l.length then (if a ≤ p ∧ p < a + K then v.testBit (p - a) else l.getD p false)
      else false := by
  simp only [wrBits, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases h1 : p < l.length
  · rw [if_pos h1, List.getElem?_eq_getElem h1]
    by_cases h2 : a ≤ p ∧ p < a + K <;> simp [h2]
  · rw [if_neg h1, List.getElem?_eq_none (by omega)]
    simp
theorem wrBits_getD_out (l : List Bool) (a K v p : ℕ) (h : p < a ∨ a + K ≤ p) :
    (wrBits l a K v).getD p false = l.getD p false := by
  rw [wrBits_getD]
  split_ifs with h1 h2
  · omega
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ p)]
theorem wrBits_getD_in (l : List Bool) (a K v p : ℕ) (h1 : a ≤ p) (h2 : p < a + K)
    (hl : a + K ≤ l.length) : (wrBits l a K v).getD p false = v.testBit (p - a) := by
  rw [wrBits_getD, if_pos (by omega), if_pos ⟨h1, h2⟩]
theorem rdBits_wrBits_same (l : List Bool) (a K v : ℕ) (hl : a + K ≤ l.length) :
    rdBits (wrBits l a K v) a K = v % 2 ^ K := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rdBits_testBit, Nat.testBit_mod_two_pow]
  by_cases ht : t < K
  · simp only [ht, decide_true, Bool.true_and]
    rw [wrBits_getD_in _ _ _ _ _ (by omega) (by omega) hl]
    congr 1; omega
  · simp [ht]
theorem planeVal_eq (Dt : List Bool) (a WB κ s : ℕ) :
    planeVal Dt a WB κ s = bs (fun j => Dt.getD (a + j * 2 ^ WB + s) false) κ := rfl
theorem planeVal_lt (Dt : List Bool) (a WB κ s : ℕ) : planeVal Dt a WB κ s < 2 ^ κ := bs_lt _ _
theorem planeVal_testBit (Dt : List Bool) (a WB κ s j : ℕ) :
    (planeVal Dt a WB κ s).testBit j = (decide (j < κ) && Dt.getD (a + j * 2 ^ WB + s) false) :=
  bs_testBit _ _ _
theorem bs_update (f g : ℕ → Bool) (K j : ℕ) (hj : j < K) (h : ∀ j' < K, j' ≠ j → g j' = f j') :
    bs g K = bs f K - (f j).toNat * 2 ^ j + (g j).toNat * 2 ^ j := by
  have key : ∀ (h' : ℕ → Bool), bs h' K =
      (∑ j' ∈ (Finset.range K).erase j, (h' j').toNat * 2 ^ j') + (h' j).toNat * 2 ^ j := by
    intro h'
    unfold bs
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hj)]
  rw [key g, key f]
  have : (∑ j' ∈ (Finset.range K).erase j, (g j').toNat * 2 ^ j') =
      ∑ j' ∈ (Finset.range K).erase j, (f j').toNat * 2 ^ j' := by
    apply Finset.sum_congr rfl
    intro j' hj'
    rw [Finset.mem_erase, Finset.mem_range] at hj'
    rw [h j' hj'.2 hj'.1]
  rw [this]
  omega
theorem bs_testBit' (f : ℕ → Bool) (K j : ℕ) (hj : j < K) : (bs f K).testBit j = f j := by
  rw [bs_testBit]; simp [hj]
theorem clog_le_log_succ (W : ℕ) (hW : 1 ≤ W) : Nat.clog 2 W ≤ Nat.log 2 W + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) W).le
theorem pow_clog_le_two_mul (x : ℕ) (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 x = k + 1 := ⟨(Nat.clog 2 x).pred, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hk] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]; omega
  · have : x = 1 := by omega
    subst this; simp
theorem le_pow_clog2 (x : ℕ) : x ≤ 2 ^ Nat.clog 2 x := Nat.le_pow_clog (by norm_num) x
end EVC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
open EVC
variable (P : EP)
theorem lay_W : P.lay.W = P.W := rfl
theorem lay_κ : P.lay.κ = P.κ := rfl
theorem lay_LS : P.lay.LS = P.LS := rfl
theorem lay_WB : P.lay.WB = P.WB := rfl
theorem lay_KB : P.lay.KB = P.KB := rfl
theorem lay_SB : P.lay.SB = P.SB := rfl
theorem lay_R0 : P.lay.R0 = P.R0 := rfl
theorem lay_D : P.lay.D = P.C.depth := rfl
theorem blk_eq (ℓ i : ℕ) : P.lay.blk ℓ i = P.R0 + (ℓ * 2 ^ P.LS + i) * 2 ^ P.SB := rfl
theorem slot_eq (ℓ i t : ℕ) : P.lay.slot ℓ i t = P.lay.blk ℓ i + t * 2 ^ P.WB := rfl
theorem slot_add (ℓ i t j : ℕ) : P.lay.slot ℓ i t + j * 2 ^ P.WB = P.lay.slot ℓ i (t + j) := by
  rw [slot_eq, slot_eq, add_mul, add_assoc]
theorem slot_zero (ℓ i : ℕ) : P.lay.slot ℓ i 0 = P.lay.blk ℓ i := by
  rw [slot_eq]; simp
theorem SB_eq : 2 ^ P.SB = 2 ^ P.WB * 2 ^ (P.KB + 3) := by
  rw [← pow_add]; unfold EP.SB; ring_nf
theorem R0_eq : P.R0 = P.base + 4 * 2 ^ P.WB + P.HP * 2 ^ P.WB := rfl
theorem HB_eq : P.HB = P.base + 4 * 2 ^ P.WB := rfl
theorem lay_HB : P.lay.HB = P.HB := rfl
theorem lay_hp : P.lay.hp = P.hp := rfl
theorem heap_eq (ℓ i v : ℕ) : P.lay.heap ℓ i v = P.HB + (P.hp ℓ i + v) * 2 ^ P.WB := rfl
theorem κ_pos (h : EHyp P) : 1 ≤ P.κ := h.κ_le.1
theorem W_pos (h : EHyp P) : 1 ≤ P.W := le_trans h.κ_le.1 h.κ_le.2
theorem W_le (h : EHyp P) : P.W ≤ 2 ^ P.WB := le_pow_clog2 _
theorem κ_le_KB : P.κ ≤ 2 ^ P.KB := le_pow_clog2 _
theorem big_le (h : EHyp P) :
    P.R0 + (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB ≤ P.len := by
  have hsp := h.space
  unfold evalSpace at hsp
  have hW1 := W_pos P h
  have hWB : 2 ^ P.WB ≤ 2 ^ (Nat.log 2 P.W + 1) :=
    Nat.pow_le_pow_right (by norm_num) (clog_le_log_succ _ hW1)
  have hWB2 : 2 ^ P.WB ≤ 2 * P.W := pow_clog_le_two_mul _ hW1
  have hKB : 2 ^ P.KB ≤ 2 * P.κ := pow_clog_le_two_mul _ (κ_pos P h)
  have hSB : 2 ^ P.SB ≤ 2 ^ (Nat.log 2 P.W + 1) * (16 * P.κ) := by
    rw [SB_eq, pow_add]
    calc 2 ^ P.WB * (2 ^ P.KB * 2 ^ 3)
        ≤ 2 ^ (Nat.log 2 P.W + 1) * ((2 * P.κ) * 2 ^ 3) :=
          Nat.mul_le_mul hWB (Nat.mul_le_mul_right _ hKB)
      _ = _ := by ring
  have h1 : (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB ≤
      2 ^ (Nat.log 2 P.W + 1) * (16 * P.κ * 2 ^ P.LS * (P.C.depth + 1)) := by
    calc (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB
        ≤ (P.C.depth + 1) * 2 ^ P.LS * (2 ^ (Nat.log 2 P.W + 1) * (16 * P.κ)) :=
          Nat.mul_le_mul_left _ hSB
      _ = _ := by ring
  have h2 : P.HP * 2 ^ P.WB ≤ 2 ^ (Nat.log 2 P.W + 1) * P.HP := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hWB
  have h3 : 2 ^ (Nat.log 2 P.W + 1) * (16 * P.κ * 2 ^ P.LS * (P.C.depth + 1) + P.HP) =
      2 ^ (Nat.log 2 P.W + 1) * (16 * P.κ * 2 ^ P.LS * (P.C.depth + 1)) +
        2 ^ (Nat.log 2 P.W + 1) * P.HP := by ring
  rw [R0_eq]
  omega
theorem lay_bounds' (h : EHyp P) :
    1 ≤ P.W ∧ P.W ≤ 2 ^ P.WB ∧ P.WB ≤ Nat.log 2 P.W + 1 ∧ P.KB ≤ Nat.log 2 P.W + 1 ∧
      P.κ ≤ 2 ^ P.KB ∧ P.base + 3 * P.W ≤ P.R0 ∧ P.LS < P.W ∧ P.SB < P.W ∧ P.WB < P.W ∧
      P.base + P.LS + P.W ≤ P.len ∧ P.base + P.SB + P.W ≤ P.len ∧ P.base + 3 * P.W ≤ P.len ∧
      P.R0 + (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB ≤ P.len := by
  have hW1 := W_pos P h
  have hWle := W_le P h
  have hbig := big_le P h
  have hlen := h.len_lt
  have hLSp : 2 ^ P.LS ≤ (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB := by
    have := Nat.one_le_two_pow (n := P.SB)
    calc 2 ^ P.LS = 1 * 2 ^ P.LS * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) this
  have hSBp : 2 ^ P.SB ≤ (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB := by
    have := Nat.one_le_two_pow (n := P.LS)
    calc 2 ^ P.SB = 1 * 1 * 2 ^ P.SB := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) this)
  have hR0 := R0_eq P
  have hHP0 : 0 ≤ P.HP * 2 ^ P.WB := Nat.zero_le _
  have hLS : P.LS < P.W := by
    have : 2 ^ P.LS < 2 ^ P.W := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have hSB : P.SB < P.W := by
    have : 2 ^ P.SB < 2 ^ P.W := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have hWBSB : P.WB ≤ P.SB := by unfold EP.SB; omega
  have h1 : P.LS < 2 ^ P.LS := Nat.lt_two_pow_self
  have h2 : P.SB < 2 ^ P.SB := Nat.lt_two_pow_self
  refine ⟨hW1, hWle, clog_le_log_succ _ hW1, ?_, κ_le_KB P, by omega, hLS, hSB, by omega,
    by omega, by omega, by omega, hbig⟩
  exact le_trans (Nat.clog_mono_right 2 h.κ_le.2) (clog_le_log_succ _ hW1)
theorem slotT (h : EHyp P) (ℓ i t : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (ht : Slot P.C P.lay ℓ i t) : (t + 1) * 2 ^ P.WB ≤ 2 ^ P.SB := by
  rw [SB_eq, mul_comm]
  apply Nat.mul_le_mul_left
  have hK := κ_le_KB P
  have hp : 2 ^ (P.KB + 3) = 8 * 2 ^ P.KB := by rw [pow_add]; ring
  have h1 := Nat.one_le_two_pow (n := P.KB)
  unfold Slot at ht
  rw [lay_κ, lay_KB] at ht
  split_ifs at ht with hv
  · rcases ht with ht | ⟨hℓ1, v, j, hv4, hj, rfl⟩
    · omega
    · have hmd := h.vec_md ℓ i hℓ1 hℓ hi hv
      have : (v + 1) * 2 ^ P.KB + j + 1 ≤ 8 * 2 ^ P.KB := by nlinarith
      omega
  · rcases ht with rfl | ⟨_, rfl⟩ <;> omega
theorem blk_lt' (h : EHyp P) (ℓ i : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ) :
    P.lay.blk ℓ i + 2 ^ P.SB ≤ P.len := by
  have hbig := big_le P h
  have hs := h.size_le ℓ hℓ
  rw [blk_eq]
  have : (ℓ * 2 ^ P.LS + i + 1) ≤ (P.C.depth + 1) * 2 ^ P.LS := by nlinarith
  have := Nat.mul_le_mul_right (2 ^ P.SB) this
  nlinarith
theorem slot_lt' (h : EHyp P) (ℓ i t : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (ht : Slot P.C P.lay ℓ i t) : P.lay.slot ℓ i t + P.W ≤ P.len := by
  have h1 := blk_lt' P h ℓ i hℓ hi
  have h2 := slotT P h ℓ i t hℓ hi ht
  have h3 := W_le P h
  rw [slot_eq]
  nlinarith
theorem radix {m A r A' r' : ℕ} (hr : r < m) (hr' : r' < m) (h : A * m + r = A' * m + r') :
    A = A' ∧ r = r' := by
  have hm : 0 < m := by omega
  have e1 : (A * m + r) / m = A := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]
  have e2 : (A' * m + r') / m = A' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr', zero_add]
  have hA : A = A' := by rw [← e1, ← e2, h]
  subst hA
  exact ⟨rfl, by omega⟩
theorem cell_inj (h : EHyp P) {ℓ i t o ℓ' i' t' o' : ℕ} (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (ht : Slot P.C P.lay ℓ i t) (hℓ' : ℓ' ≤ P.C.depth)
    (hi' : i' < P.C.size ℓ') (ht' : Slot P.C P.lay ℓ' i' t') (ho : o < P.W) (ho' : o' < P.W)
    (he : P.lay.slot ℓ i t + o = P.lay.slot ℓ' i' t' + o') :
    ℓ = ℓ' ∧ i = i' ∧ t = t' ∧ o = o' := by
  have hW := W_le P h
  have s1 := slotT P h ℓ i t hℓ hi ht
  have s2 := slotT P h ℓ' i' t' hℓ' hi' ht'
  have hs1 := h.size_le ℓ hℓ
  have hs2 := h.size_le ℓ' hℓ'
  rw [slot_eq, slot_eq, blk_eq, blk_eq] at he
  have he2 : (ℓ * 2 ^ P.LS + i) * 2 ^ P.SB + (t * 2 ^ P.WB + o) =
      (ℓ' * 2 ^ P.LS + i') * 2 ^ P.SB + (t' * 2 ^ P.WB + o') := by omega
  obtain ⟨e1, e2⟩ := radix (by nlinarith) (by nlinarith) he2
  obtain ⟨e3, e4⟩ := radix (m := 2 ^ P.LS) (by omega) (by omega) e1
  obtain ⟨e5, e6⟩ := radix (m := 2 ^ P.WB) (by omega) (by omega) e2
  exact ⟨e3, e4, e5, e6⟩
theorem word_off (h : EHyp P) {ℓ i t ℓ' i' t' o : ℕ} (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (ht : Slot P.C P.lay ℓ i t) (hℓ' : ℓ' ≤ P.C.depth)
    (hi' : i' < P.C.size ℓ') (ht' : Slot P.C P.lay ℓ' i' t') (ho : o < P.W)
    (hne : ¬ (ℓ = ℓ' ∧ i = i' ∧ t = t')) :
    P.lay.slot ℓ' i' t' + o < P.lay.slot ℓ i t ∨
      P.lay.slot ℓ i t + P.W ≤ P.lay.slot ℓ' i' t' + o := by
  by_contra hc
  push Not at hc
  have := cell_inj P h (o := P.lay.slot ℓ' i' t' + o - P.lay.slot ℓ i t) hℓ hi ht hℓ' hi' ht'
    (by omega) ho (by omega)
  exact hne ⟨this.1, this.2.1, this.2.2.1⟩
theorem heap_lt' (h : EHyp P) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i) :
    P.base + 3 * P.W ≤ P.lay.heap ℓ i v ∧ P.lay.heap ℓ i v + P.W ≤ P.R0 := by
  have hW := W_le P h
  have := h.hp_le ℓ i h1 hℓ hi hv
  have e : (P.hp ℓ i + v + 1) * 2 ^ P.WB ≤ P.HP * 2 ^ P.WB := Nat.mul_le_mul_right _ (by omega)
  rw [heap_eq, HB_eq, R0_eq]
  constructor
  · have := Nat.zero_le ((P.hp ℓ i + v) * 2 ^ P.WB); omega
  · rw [add_mul] at e; omega
theorem slot_ge_R0 (ℓ i t : ℕ) : P.R0 ≤ P.lay.slot ℓ i t := by
  rw [slot_eq, blk_eq]; omega
theorem heap_inj (h : EHyp P) {ℓ i v o ℓ' i' v' o' : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i)
    (h1' : 1 ≤ ℓ') (hℓ' : ℓ' ≤ P.C.depth)
    (hi' : i' < P.C.size ℓ') (hv' : P.C.vec ℓ' i' = false) (hvm' : v' < P.C.md ℓ' i')
    (ho : o < P.W) (ho' : o' < P.W)
    (he : P.lay.heap ℓ i v + o = P.lay.heap ℓ' i' v' + o') :
    ℓ = ℓ' ∧ i = i' ∧ v = v' ∧ o = o' := by
  have hW := W_le P h
  rw [heap_eq, heap_eq] at he
  obtain ⟨e1, e2⟩ := radix (m := 2 ^ P.WB) (A := P.hp ℓ i + v) (A' := P.hp ℓ' i' + v') (r := o) (r' := o')
    (by omega) (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := h.hp_disj ℓ i ℓ' i' v v' h1 hℓ hi hv h1' hℓ' hi' hv' hvm hvm' e1
  exact ⟨rfl, rfl, by omega, e2⟩
theorem heap_off (h : EHyp P) {ℓ i v ℓ' i' v' o : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i)
    (h1' : 1 ≤ ℓ') (hℓ' : ℓ' ≤ P.C.depth)
    (hi' : i' < P.C.size ℓ') (hv' : P.C.vec ℓ' i' = false) (hvm' : v' < P.C.md ℓ' i')
    (ho : o < P.W) (hne : ¬ (ℓ = ℓ' ∧ i = i' ∧ v = v')) :
    P.lay.heap ℓ' i' v' + o < P.lay.heap ℓ i v ∨
      P.lay.heap ℓ i v + P.W ≤ P.lay.heap ℓ' i' v' + o := by
  by_contra hc
  push Not at hc
  have := heap_inj P h (o := P.lay.heap ℓ' i' v' + o - P.lay.heap ℓ i v) h1 hℓ hi hv hvm
    h1' hℓ' hi' hv' hvm' (by omega) ho (by omega)
  exact hne ⟨this.1, this.2.1, this.2.2.1⟩
theorem regCell_ge' (h : EHyp P) (p : ℕ) (hp : RegCell P.C P.lay p) : P.HB ≤ p ∧ p < P.len := by
  have hbig := big_le P h
  rcases hp with ⟨ℓ, i, t, hℓ, hi, ht, h1, h2⟩ | ⟨ℓ, i, v, h0, hℓ, hi, hv, hvm, h1, h2⟩
  · rw [lay_D] at hℓ
    have := slot_lt' P h ℓ i t hℓ hi ht
    rw [lay_W] at h2
    have := slot_ge_R0 P ℓ i t
    have : P.HB ≤ P.R0 := by rw [HB_eq, R0_eq]; omega
    omega
  · rw [lay_D] at hℓ
    rw [lay_W] at h2
    have := heap_lt' P h ℓ i v h0 hℓ hi hv hvm
    have : P.HB ≤ P.lay.heap ℓ i v := by rw [heap_eq]; omega
    have : P.R0 ≤ P.len := by omega
    omega
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
open EVC
variable (P : EP)
theorem dec_out (Dt : List Bool) (ℓ i s : ℕ) : P.dec Dt (.out ℓ i s) =
    if ℓ ≤ P.C.depth ∧ P.C.Live ℓ i s = true then
      (if P.C.vec ℓ i then (planeVal Dt (P.lay.blk ℓ i) P.WB P.κ s : ℤ)
       else (rdBits Dt (P.lay.blk ℓ i) P.W : ℤ))
    else 0 := rfl
theorem dec_hv (Dt : List Bool) (ℓ i v s : ℕ) : P.dec Dt (.hv ℓ i v s) =
    if 1 ≤ ℓ ∧ ℓ ≤ P.C.depth ∧ P.C.Live ℓ i s = true ∧ v < P.C.md ℓ i then
      (if P.C.vec ℓ i then (planeVal Dt (P.lay.slot ℓ i ((v + 1) * 2 ^ P.KB)) P.WB P.κ s : ℤ)
       else (rdBits Dt (P.lay.heap ℓ i v) P.W : ℤ))
    else 0 := rfl
theorem dec_g (Dt : List Bool) (ℓ i : ℕ) : P.dec Dt (.g ℓ i) =
    if 1 ≤ ℓ ∧ ℓ ≤ P.C.depth ∧ i < P.C.size ℓ ∧ P.C.vec ℓ i = false then
      (rdBits Dt (P.lay.slot ℓ i 1) P.W : ℤ)
    else 0 := rfl
theorem live_iff (ℓ i s : ℕ) :
    P.C.Live ℓ i s = true ↔ i < P.C.size ℓ ∧ s < P.C.lanes ℓ i := by
  simp [VC.Live]
theorem lanes_vec (h : EHyp P) (ℓ i : ℕ) (hv : P.C.vec ℓ i = true) : P.C.lanes ℓ i = P.W := by
  simp [VC.lanes, hv, h.F_eq]
theorem lanes_item (ℓ i : ℕ) (hv : P.C.vec ℓ i = false) : P.C.lanes ℓ i = 1 := by
  simp [VC.lanes, hv]
theorem slot_vec_out (ℓ i j : ℕ) (hv : P.C.vec ℓ i = true) (hj : j < P.κ) :
    Slot P.C P.lay ℓ i j := by
  unfold Slot; rw [if_pos hv]; exact Or.inl hj
theorem slot_vec_hv (ℓ i v j : ℕ) (hv : P.C.vec ℓ i = true) (hℓ : 1 ≤ ℓ) (hvm : v < P.C.md ℓ i)
    (hj : j < P.κ) : Slot P.C P.lay ℓ i ((v + 1) * 2 ^ P.KB + j) := by
  unfold Slot; rw [if_pos hv]; exact Or.inr ⟨hℓ, v, j, hvm, hj, rfl⟩
theorem slot_item_out (ℓ i : ℕ) (hv : P.C.vec ℓ i = false) : Slot P.C P.lay ℓ i 0 := by
  unfold Slot; rw [if_neg (by simp [hv])]; exact Or.inl rfl
theorem slot_item_g (ℓ i : ℕ) (hv : P.C.vec ℓ i = false) (hℓ : 1 ≤ ℓ) : Slot P.C P.lay ℓ i 1 := by
  unfold Slot; rw [if_neg (by simp [hv])]; exact Or.inr ⟨hℓ, rfl⟩
def NRead (n : MN) (ℓ' i' t' : ℕ) : Prop :=
  match n with
  | .out ℓ i s => ℓ' = ℓ ∧ i' = i ∧
      (if P.C.vec ℓ i then t' < P.κ ∧ s < P.W else t' = 0 ∧ s = 0)
  | .hv ℓ i v s => ℓ' = ℓ ∧ i' = i ∧
      (if P.C.vec ℓ i then (∃ j, j < P.κ ∧ t' = (v + 1) * 2 ^ P.KB + j) ∧ s < P.W
       else False)
  | .g ℓ i => ℓ' = ℓ ∧ i' = i ∧ t' = 1 ∧ P.C.vec ℓ i = false
theorem pv_cell (Dt : List Bool) (ℓ i t j s : ℕ) :
    Dt.getD (P.lay.slot ℓ i t + j * 2 ^ P.WB + s) false =
      Dt.getD (P.lay.slot ℓ i (t + j) + s) false := by
  rw [slot_add]
theorem dec_unch (h : EHyp P) (Dt Dt' : List Bool) (n : MN)
    (hc : ∀ ℓ' i' t' o, ℓ' ≤ P.C.depth → i' < P.C.size ℓ' → Slot P.C P.lay ℓ' i' t' →
      NRead P n ℓ' i' t' → o < P.W →
      Dt'.getD (P.lay.slot ℓ' i' t' + o) false = Dt.getD (P.lay.slot ℓ' i' t' + o) false)
    (hh : ∀ ℓ' i' v o, 1 ≤ ℓ' → ℓ' ≤ P.C.depth → i' < P.C.size ℓ' → P.C.vec ℓ' i' = false →
      v < P.C.md ℓ' i' → n = .hv ℓ' i' v 0 → o < P.W →
      Dt'.getD (P.lay.heap ℓ' i' v + o) false = Dt.getD (P.lay.heap ℓ' i' v + o) false) :
    P.dec Dt' n = P.dec Dt n := by
  cases n with
  | out ℓ i s =>
    rw [dec_out, dec_out]
    split_ifs with h1 hv
    · obtain ⟨hℓ, hl⟩ := h1
      rw [live_iff, lanes_vec P h ℓ i hv] at hl
      congr 1
      rw [planeVal_eq, planeVal_eq]
      apply bs_congr
      intro j hj
      rw [← slot_zero, pv_cell, pv_cell, zero_add]
      exact hc ℓ i j s hℓ hl.1 (slot_vec_out P ℓ i j hv hj) ⟨rfl, rfl, by simp [hv, hj, hl.2]⟩ hl.2
    · obtain ⟨hℓ, hl⟩ := h1
      have hv' : P.C.vec ℓ i = false := by simpa using hv
      rw [live_iff, lanes_item P ℓ i hv'] at hl
      congr 1
      apply rdBits_congr
      intro j hj
      rw [← slot_zero]
      exact hc ℓ i 0 j hℓ hl.1 (slot_item_out P ℓ i hv') ⟨rfl, rfl, by simp [hv']; omega⟩ hj
    · rfl
  | hv ℓ i v s =>
    rw [dec_hv, dec_hv]
    split_ifs with h1 hv
    · obtain ⟨hℓ1, hℓ, hl, hvm⟩ := h1
      rw [live_iff, lanes_vec P h ℓ i hv] at hl
      congr 1
      rw [planeVal_eq, planeVal_eq]
      apply bs_congr
      intro j hj
      rw [pv_cell, pv_cell]
      exact hc ℓ i _ s hℓ hl.1 (slot_vec_hv P ℓ i v j hv hℓ1 hvm hj)
        ⟨rfl, rfl, by simp only [hv, if_true]; exact ⟨⟨j, hj, rfl⟩, hl.2⟩⟩ hl.2
    · obtain ⟨hℓ1, hℓ, hl, hvm⟩ := h1
      have hv' : P.C.vec ℓ i = false := by simpa using hv
      rw [live_iff, lanes_item P ℓ i hv'] at hl
      congr 1
      apply rdBits_congr
      intro j hj
      have hs0 : s = 0 := by omega
      subst hs0
      exact hh ℓ i v j hℓ1 hℓ hl.1 hv' hvm rfl hj
    · rfl
  | g ℓ i =>
    rw [dec_g, dec_g]
    split_ifs with h1
    · obtain ⟨hℓ1, hℓ, hi, hv⟩ := h1
      congr 1
      apply rdBits_congr
      intro j hj
      exact hc ℓ i 1 j hℓ hi (slot_item_g P ℓ i hv hℓ1) ⟨rfl, rfl, rfl, hv⟩ hj
    · rfl
theorem blk_ge (ℓ i : ℕ) : P.base ≤ P.lay.blk ℓ i := by
  rw [blk_eq, R0_eq]; omega
theorem slot_ge (ℓ i t : ℕ) : P.base ≤ P.lay.slot ℓ i t := by
  have := blk_ge P ℓ i; rw [slot_eq]; omega
theorem heap_ge (ℓ i v : ℕ) : P.base ≤ P.lay.heap ℓ i v := by
  rw [heap_eq, HB_eq]; omega
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
open EVC
variable (P : EP)
def itemName (ℓ i t : ℕ) : MN :=
  if t = 0 then .out ℓ i 0 else if t = 1 then .g ℓ i else .hv ℓ i (t - 2) 0
def vecName (ℓ i o s : ℕ) : MN := if o = 0 then .out ℓ i s else .hv ℓ i (o - 1) s
def setBitN (x j : ℕ) (b : Bool) : ℕ := x - (x.testBit j).toNat * 2 ^ j + b.toNat * 2 ^ j
theorem lay_bounds (h : EHyp P) :
    1 ≤ P.W ∧ P.W ≤ 2 ^ P.WB ∧ P.WB ≤ Nat.log 2 P.W + 1 ∧ P.KB ≤ Nat.log 2 P.W + 1 ∧
      P.κ ≤ 2 ^ P.KB ∧ P.base + 3 * P.W ≤ P.R0 ∧ P.LS < P.W ∧ P.SB < P.W ∧ P.WB < P.W ∧
      P.base + P.LS + P.W ≤ P.len ∧ P.base + P.SB + P.W ≤ P.len ∧ P.base + 3 * P.W ≤ P.len ∧
      P.R0 + (P.C.depth + 1) * 2 ^ P.LS * 2 ^ P.SB ≤ P.len := by
  exact lay_bounds' P h
theorem blk_lt (h : EHyp P) (ℓ i : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ) :
    P.lay.blk ℓ i + 2 ^ P.SB ≤ P.len := by
  exact blk_lt' P h ℓ i hℓ hi
theorem slot_lt (h : EHyp P) (ℓ i t : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (ht : Slot P.C P.lay ℓ i t) : P.lay.slot ℓ i t + P.W ≤ P.len := by
  exact slot_lt' P h ℓ i t hℓ hi ht
theorem cb_aux {n K : ℕ} (h : n < 2 ^ K) : (0 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < ((2 ^ K : ℕ) : ℤ) :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩
theorem cb_zero (K : ℕ) : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < ((2 ^ K : ℕ) : ℤ) :=
  ⟨le_rfl, by exact_mod_cast Nat.two_pow_pos K⟩
theorem dec_canon (Dt : List Bool) (n : MN) :
    0 ≤ P.dec Dt n ∧ P.dec Dt n < (modOf P.C P.W P.κ n : ℤ) := by
  cases n with
  | out ℓ i s =>
    rw [dec_out]; simp only [modOf]
    by_cases h1 : ℓ ≤ P.C.depth ∧ P.C.Live ℓ i s = true <;> by_cases h2 : P.C.vec ℓ i = true <;>
      simp only [h1, h2, if_true, if_false, and_true, and_false]
    · exact cb_aux (planeVal_lt Dt _ P.WB P.κ s)
    · exact cb_aux (rdBits_lt Dt _ P.W)
    · exact cb_zero _
    · exact cb_zero _
  | hv ℓ i v s =>
    rw [dec_hv]; simp only [modOf]
    by_cases h1 : 1 ≤ ℓ ∧ ℓ ≤ P.C.depth ∧ P.C.Live ℓ i s = true ∧ v < P.C.md ℓ i <;>
      by_cases h2 : P.C.vec ℓ i = true <;> simp only [h1, h2, if_true, if_false]
    · exact cb_aux (planeVal_lt Dt _ P.WB P.κ s)
    · exact cb_aux (rdBits_lt Dt _ P.W)
    · exact cb_zero _
    · exact cb_zero _
  | g ℓ i =>
    rw [dec_g]; simp only [modOf]
    by_cases h1 : 1 ≤ ℓ ∧ ℓ ≤ P.C.depth ∧ i < P.C.size ℓ ∧ P.C.vec ℓ i = false <;>
      simp only [h1, if_true, if_false]
    · exact cb_aux (rdBits_lt Dt _ P.W)
    · exact cb_zero _
theorem cong_canon_eq {μ μ' : MRegs} (h : P.cong μ μ')
    (h1 : ∀ n, 0 ≤ μ n ∧ μ n < (modOf P.C P.W P.κ n : ℤ))
    (h2 : ∀ n, 0 ≤ μ' n ∧ μ' n < (modOf P.C P.W P.κ n : ℤ)) : μ = μ' := by
  funext n
  have e := h n
  unfold Int.ModEq at e
  rwa [Int.emod_eq_of_lt (h1 n).1 (h1 n).2, Int.emod_eq_of_lt (h2 n).1 (h2 n).2] at e
theorem frame_refl (Dt : List Bool) : P.frame Dt Dt := ⟨rfl, fun _ _ => rfl⟩
theorem frame_trans {D1 D2 D3 : List Bool} (h1 : P.frame D1 D2) (h2 : P.frame D2 D3) :
    P.frame D1 D3 :=
  ⟨h2.1.trans h1.1, fun p hp => (h2.2 p hp).trans (h1.2 p hp)⟩
theorem regCell_ge (h : EHyp P) (p : ℕ) (hp : RegCell P.C P.lay p) : P.HB ≤ p ∧ p < P.len := by
  exact regCell_ge' P h p hp
theorem dec_congr (h : EHyp P) (Dt Dt' : List Bool)
    (hD : ∀ p, P.base ≤ p → Dt'.getD p false = Dt.getD p false) : P.dec Dt' = P.dec Dt := by
  funext n
  apply dec_unch P h
  · intro ℓ' i' t' o _ _ _ _ _
    exact hD _ (le_trans (slot_ge P ℓ' i' t') (Nat.le_add_right _ _))
  · intro ℓ' i' v o _ _ _ _ _ _ _
    exact hD _ (le_trans (heap_ge P ℓ' i' v) (Nat.le_add_right _ _))
theorem nread_item (ℓ i t : ℕ) (hv : P.C.vec ℓ i = false) (n : MN) (hr : NRead P n ℓ i t) :
    n = itemName ℓ i t := by
  cases n with
  | out ℓ' i' s =>
    obtain ⟨rfl, rfl, hr⟩ := hr
    rw [if_neg (by simp [hv])] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [itemName]
  | hv ℓ' i' v s =>
    obtain ⟨rfl, rfl, hr⟩ := hr
    rw [if_neg (by simp [hv])] at hr
    exact hr.elim
  | g ℓ' i' =>
    obtain ⟨rfl, rfl, rfl, _⟩ := hr
    simp [itemName]
theorem wr_frame (h : EHyp P) (ℓ i t : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (ht : Slot P.C P.lay ℓ i t) (Dt : List Bool) (u : ℕ) :
    P.frame Dt (wrBits Dt (P.lay.slot ℓ i t) P.W u) := by
  refine ⟨wrBits_length _ _ _ _, fun p hp => ?_⟩
  apply wrBits_getD_out
  by_contra hc
  push Not at hc
  exact hp (Or.inl ⟨ℓ, i, t, hℓ, hi, ht, hc.1, hc.2⟩)
theorem getD_of_rd (Dt Dt' : List Bool) (a K p : ℕ) (h : rdBits Dt a K = rdBits Dt' a K)
    (h1 : a ≤ p) (h2 : p < a + K) : Dt.getD p false = Dt'.getD p false := by
  have e := congrArg (fun x => Nat.testBit x (p - a)) h
  simp only [rdBits_testBit, show p - a < K by omega, decide_true, Bool.true_and,
    show a + (p - a) = p by omega] at e
  exact e
theorem slot_vec_o (ℓ i o j : ℕ) (hv : P.C.vec ℓ i = true)
    (ho : o = 0 ∨ (1 ≤ ℓ ∧ 1 ≤ o ∧ o - 1 < P.C.md ℓ i)) (hj : j < P.κ) :
    Slot P.C P.lay ℓ i (o * 2 ^ P.KB + j) := by
  rcases ho with rfl | ⟨hℓ1, ho1, hom⟩
  · simpa using slot_vec_out P ℓ i j hv hj
  · have := slot_vec_hv P ℓ i (o - 1) j hv hℓ1 hom hj
    rwa [show o - 1 + 1 = o by omega] at this
theorem dec_vec (h : EHyp P) (ℓ i o s : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) (ho : o = 0 ∨ (1 ≤ ℓ ∧ 1 ≤ o ∧ o - 1 < P.C.md ℓ i))
    (hs : s < P.W) (Dt : List Bool) :
    P.dec Dt (vecName ℓ i o s) = (planeVal Dt (P.lay.slot ℓ i (o * 2 ^ P.KB)) P.WB P.κ s : ℤ) := by
  have hl : P.C.Live ℓ i s = true := (live_iff P ℓ i s).2 ⟨hi, by rw [lanes_vec P h ℓ i hv]; exact hs⟩
  rcases ho with rfl | ⟨hℓ1, ho1, hom⟩
  · simp only [vecName, if_true]
    rw [dec_out, if_pos ⟨hℓ, hl⟩, if_pos hv, zero_mul, slot_zero]
  · simp only [vecName, show o ≠ 0 by omega, if_false]
    rw [dec_hv, if_pos ⟨hℓ1, hℓ, hl, hom⟩, if_pos hv, show o - 1 + 1 = o by omega]
theorem item_read (h : EHyp P) (ℓ i t : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = false) (ht : Slot P.C P.lay ℓ i t) (Dt : List Bool)
    (hl : Dt.length = P.len) :
    (rdBits Dt (P.lay.slot ℓ i t) P.W : ℤ) = P.dec Dt (itemName ℓ i t) := by
  unfold Slot at ht
  rw [if_neg (by simp [hv])] at ht
  have hl0 : P.C.Live ℓ i 0 = true :=
    (live_iff P ℓ i 0).2 ⟨hi, by rw [lanes_item P ℓ i hv]; omega⟩
  rcases ht with rfl | ⟨hℓ1, rfl⟩
  · simp only [itemName, if_true]
    rw [dec_out, if_pos ⟨hℓ, hl0⟩, if_neg (by simp [hv]), slot_zero]
  · simp only [itemName, show (1 : ℕ) ≠ 0 by omega, if_false, if_true]
    rw [dec_g, if_pos ⟨hℓ1, hℓ, hi, hv⟩]
theorem item_write (h : EHyp P) (ℓ i t : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = false) (ht : Slot P.C P.lay ℓ i t) (Dt : List Bool)
    (hl : Dt.length = P.len) (u : ℕ) :
    P.dec (wrBits Dt (P.lay.slot ℓ i t) P.W u) =
        Function.update (P.dec Dt) (itemName ℓ i t) ((u % 2 ^ P.W : ℕ) : ℤ) ∧
      P.frame Dt (wrBits Dt (P.lay.slot ℓ i t) P.W u) := by
  have hlt := slot_lt' P h ℓ i t hℓ hi ht
  have hl' : (wrBits Dt (P.lay.slot ℓ i t) P.W u).length = P.len := by rw [wrBits_length, hl]
  refine ⟨?_, wr_frame P h ℓ i t hℓ hi ht Dt u⟩
  funext n
  by_cases hn : n = itemName ℓ i t
  · subst hn
    rw [Function.update_self, ← item_read P h ℓ i t hℓ hi hv ht _ hl',
      rdBits_wrBits_same _ _ _ _ (by omega)]
  · rw [Function.update_of_ne hn]
    apply dec_unch P h
    · intro ℓ' i' t' o hℓ' hi' ht' hr ho
      apply wrBits_getD_out
      apply word_off P h hℓ hi ht hℓ' hi' ht' ho
      rintro ⟨rfl, rfl, rfl⟩
      exact hn (nread_item P ℓ i t hv n hr)
    · intro ℓ' i' v o h1' hℓ' hi' hv' hvm' _ ho
      apply wrBits_getD_out
      left
      have := heap_lt' P h ℓ' i' v h1' hℓ' hi' hv' hvm'
      have := slot_ge_R0 P ℓ i t
      omega
theorem vec_read (h : EHyp P) (ℓ i o j : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) (ho : o = 0 ∨ (1 ≤ ℓ ∧ 1 ≤ o ∧ o - 1 < P.C.md ℓ i))
    (hj : j < P.κ) (Dt : List Bool) (hl : Dt.length = P.len) :
    rdBits Dt (P.lay.slot ℓ i (o * 2 ^ P.KB + j)) P.W =
      ∑ s ∈ Finset.range P.W, ((P.dec Dt (vecName ℓ i o s)).toNat.testBit j).toNat * 2 ^ s := by
  rw [rdBits_eq]
  unfold bs
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [dec_vec P h ℓ i o s hℓ hi hv ho hs, Int.toNat_natCast, planeVal_testBit, pv_cell]
  simp [hj]
theorem vec_write (h : EHyp P) (ℓ i o j : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) (ho : o = 0 ∨ (1 ≤ ℓ ∧ 1 ≤ o ∧ o - 1 < P.C.md ℓ i))
    (hj : j < P.κ) (Dt : List Bool) (hl : Dt.length = P.len) (u : ℕ) :
    let Dt' := wrBits Dt (P.lay.slot ℓ i (o * 2 ^ P.KB + j)) P.W u
    (∀ s, s < P.W → P.dec Dt' (vecName ℓ i o s) =
        (setBitN (P.dec Dt (vecName ℓ i o s)).toNat j (u.testBit s) : ℤ)) ∧
      (∀ n, (∀ s, s < P.W → n ≠ vecName ℓ i o s) → P.dec Dt' n = P.dec Dt n) ∧
      P.frame Dt Dt' := by
  intro Dt'
  have ht0 := slot_vec_o P ℓ i o j hv ho hj
  have hlt := slot_lt' P h ℓ i _ hℓ hi ht0
  refine ⟨?_, ?_, wr_frame P h ℓ i _ hℓ hi ht0 Dt u⟩
  · intro s hs
    rw [dec_vec P h ℓ i o s hℓ hi hv ho hs, dec_vec P h ℓ i o s hℓ hi hv ho hs, Int.toNat_natCast]
    congr 1
    rw [planeVal_eq, planeVal_eq]
    unfold setBitN
    rw [bs_testBit' _ _ _ hj]
    rw [bs_update (fun j' => Dt.getD (P.lay.slot ℓ i (o * 2 ^ P.KB) + j' * 2 ^ P.WB + s) false)
      (fun j' => Dt'.getD (P.lay.slot ℓ i (o * 2 ^ P.KB) + j' * 2 ^ P.WB + s) false) P.κ j hj]
    · have hgj : Dt'.getD (P.lay.slot ℓ i (o * 2 ^ P.KB) + j * 2 ^ P.WB + s) false =
          u.testBit s := by
        rw [pv_cell]
        have hlen : P.lay.slot ℓ i (o * 2 ^ P.KB + j) + P.W ≤ Dt.length := by rw [hl]; exact hlt
        rw [wrBits_getD_in _ _ _ _ _ (Nat.le_add_right _ _) (by omega) hlen,
          Nat.add_sub_cancel_left]
      rw [hgj]
    · intro j' hj' hne
      simp only [pv_cell]
      apply wrBits_getD_out
      apply word_off P h hℓ hi ht0 hℓ hi (slot_vec_o P ℓ i o j' hv ho hj') hs
      rintro ⟨-, -, he⟩
      omega
  · intro n hn
    apply dec_unch P h
    rotate_left
    · intro ℓ' i' v o2 h1' hℓ' hi' hv' hvm' _ ho2
      apply wrBits_getD_out
      left
      have := heap_lt' P h ℓ' i' v h1' hℓ' hi' hv' hvm'
      have := slot_ge_R0 P ℓ i (o * 2 ^ P.KB + j)
      omega
    intro ℓ' i' t' o' hℓ' hi' ht' hr ho'
    apply wrBits_getD_out
    apply word_off P h hℓ hi ht0 hℓ' hi' ht' ho'
    rintro ⟨e1, e2, e3⟩
    subst e1
    subst e2
    have hK := κ_le_KB P
    cases n with
    | out ℓ2 i2 s =>
      obtain ⟨rfl, rfl, hr⟩ := hr
      rw [if_pos hv] at hr
      obtain ⟨h1, h2⟩ := hr
      rw [← e3] at h1
      have ho0 : o = 0 := by
        by_contra hc
        have : 2 ^ P.KB ≤ o * 2 ^ P.KB := Nat.le_mul_of_pos_left _ (by omega)
        omega
      subst ho0
      exact hn s h2 (by simp [vecName])
    | hv ℓ2 i2 v s =>
      obtain ⟨rfl, rfl, hr⟩ := hr
      rw [if_pos hv] at hr
      obtain ⟨⟨j2, hj2, he⟩, h2⟩ := hr
      rw [← e3] at he
      have he' : o * 2 ^ P.KB + j = (v + 1) * 2 ^ P.KB + j2 := he
      obtain ⟨e4, -⟩ := radix (m := 2 ^ P.KB) (by omega) (by omega) he'
      have : vecName ℓ i o s = .hv ℓ i v s := by
        simp only [vecName, show o ≠ 0 by omega, if_false]
        congr 1; omega
      exact hn s h2 this.symm
    | g ℓ2 i2 =>
      obtain ⟨rfl, rfl, -, hg⟩ := hr
      rw [hv] at hg
      exact absurd hg (by simp)
theorem heap_lt (h : EHyp P) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i) :
    P.base + 3 * P.W ≤ P.lay.heap ℓ i v ∧ P.lay.heap ℓ i v + P.W ≤ P.R0 := by
  exact heap_lt' P h ℓ i v h1 hℓ hi hv hvm
theorem heap_read (h : EHyp P) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i) (Dt : List Bool)
    (hl : Dt.length = P.len) :
    (rdBits Dt (P.lay.heap ℓ i v) P.W : ℤ) = P.dec Dt (.hv ℓ i v 0) := by
  have hl0 : P.C.Live ℓ i 0 = true :=
    (live_iff P ℓ i 0).2 ⟨hi, by rw [lanes_item P ℓ i hv]; omega⟩
  rw [dec_hv, if_pos ⟨h1, hℓ, hl0, hvm⟩, if_neg (by simp [hv])]
theorem heap_write (h : EHyp P) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i) (Dt : List Bool)
    (hl : Dt.length = P.len) (u : ℕ) :
    P.dec (wrBits Dt (P.lay.heap ℓ i v) P.W u) =
        Function.update (P.dec Dt) (.hv ℓ i v 0) ((u % 2 ^ P.W : ℕ) : ℤ) ∧
      P.frame Dt (wrBits Dt (P.lay.heap ℓ i v) P.W u) := by
  have hlt := heap_lt' P h ℓ i v h1 hℓ hi hv hvm
  have hbig := big_le P h
  have hl' : (wrBits Dt (P.lay.heap ℓ i v) P.W u).length = P.len := by rw [wrBits_length, hl]
  refine ⟨?_, ⟨wrBits_length _ _ _ _, fun p hp => ?_⟩⟩
  · funext n
    by_cases hn : n = .hv ℓ i v 0
    · subst hn
      rw [Function.update_self, ← heap_read P h ℓ i v h1 hℓ hi hv hvm _ hl',
        rdBits_wrBits_same _ _ _ _ (by omega)]
    · rw [Function.update_of_ne hn]
      apply dec_unch P h
      · intro ℓ' i' t' o _ _ _ _ _
        apply wrBits_getD_out
        right
        have := slot_ge_R0 P ℓ' i' t'
        omega
      · intro ℓ' i' v' o h1' hℓ' hi' hv' hvm' hn' ho
        apply wrBits_getD_out
        apply heap_off P h h1 hℓ hi hv hvm h1' hℓ' hi' hv' hvm' ho
        rintro ⟨rfl, rfl, rfl⟩
        exact hn hn'
  · apply wrBits_getD_out
    by_contra hc
    push Not at hc
    exact hp (Or.inr ⟨ℓ, i, v, h1, hℓ, hi, hv, hvm, hc.1, hc.2⟩)
theorem frame_ext (h : EHyp P) (Dt Dt' : List Bool) (hf : P.frame Dt Dt')
    (hd : P.dec Dt = P.dec Dt') (hl : Dt.length = P.len) : Dt = Dt' := by
  have hl' : Dt'.length = P.len := by rw [hf.1, hl]
  have key : ∀ p, Dt.getD p false = Dt'.getD p false := by
    intro p
    by_cases hr : RegCell P.C P.lay p
    · rcases hr with ⟨ℓ, i, t, hℓ, hi, ht, h1, h2⟩ | ⟨ℓ, i, v, h0, hℓ, hi, hv, hvm, h1, h2⟩
      swap
      · rw [lay_D] at hℓ
        rw [lay_W] at h2
        apply getD_of_rd _ _ _ P.W p _ h1 h2
        have e1 := heap_read P h ℓ i v h0 hℓ hi hv hvm Dt hl
        have e2 := heap_read P h ℓ i v h0 hℓ hi hv hvm Dt' hl'
        rw [hd] at e1
        exact_mod_cast e1.trans e2.symm
      rw [lay_D] at hℓ
      rw [lay_W] at h2
      by_cases hv : P.C.vec ℓ i = true
      · have ht' := ht
        unfold Slot at ht'
        rw [if_pos hv, lay_κ, lay_KB] at ht'
        obtain ⟨o, j, ho, hj, rfl⟩ : ∃ o j, (o = 0 ∨ (1 ≤ ℓ ∧ 1 ≤ o ∧ o - 1 < P.C.md ℓ i)) ∧
            j < P.κ ∧ t = o * 2 ^ P.KB + j := by
          rcases ht' with ht' | ⟨hℓ1, v, j, hvm, hj, rfl⟩
          · exact ⟨0, t, Or.inl rfl, ht', by simp⟩
          · exact ⟨v + 1, j, Or.inr ⟨hℓ1, by omega, by simpa using hvm⟩, hj, rfl⟩
        apply getD_of_rd _ _ _ P.W p _ h1 h2
        rw [vec_read P h ℓ i o j hℓ hi hv ho hj Dt hl, vec_read P h ℓ i o j hℓ hi hv ho hj Dt' hl', hd]
      · have hv' : P.C.vec ℓ i = false := by simpa using hv
        apply getD_of_rd _ _ _ P.W p _ h1 h2
        have e1 := item_read P h ℓ i t hℓ hi hv' ht Dt hl
        have e2 := item_read P h ℓ i t hℓ hi hv' ht Dt' hl'
        rw [hd] at e1
        exact_mod_cast e1.trans e2.symm
    · exact (hf.2 p hr).symm
  apply List.ext_getElem (by rw [hl, hl'])
  intro p h1 h2
  have e := key p
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
section
variable (C : VC) (iv : ℕ → ℕ → Bool)
def DvdOK' (C : VC) (W κ : ℕ) : Prop :=
  κ ≤ W ∧ (∀ ℓ i, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → C.md ℓ i ∣ 2 ^ W) ∧
    ∀ ℓ i k, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → k < C.fanin ℓ i →
      C.vec (ℓ - 1) (C.src ℓ i k) = true → C.md ℓ i ∣ 2 ^ κ
theorem toRegs_mI (σ : ℤ) (ℓ : ℕ) (μ : MRegs) :
    toRegs C (mI C σ ℓ μ) = C.stepI σ ℓ (toRegs C μ) := by
  funext r; cases r <;> rfl
theorem toRegs_mV (σ : ℤ) (ℓ : ℕ) (μ : MRegs) :
    toRegs C (mV C σ ℓ μ) = C.stepV σ ℓ (toRegs C μ) := by
  funext r; cases r <;> rfl
theorem toRegs_mIn (σ : ℤ) (μ : MRegs) :
    toRegs C (mIn C σ iv μ) = C.stepIn σ iv (toRegs C μ) := by
  funext r; cases r <;> rfl
theorem mod_two_cases (m x : ℕ) (hx : x < 2 * m) : x % m = if x < m then x else x - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
theorem idx_lt (ρ : Regs) (ℓ i s : ℕ) (hm : 0 < C.md ℓ i) : C.idx ρ ℓ i s < C.md ℓ i := by
  unfold VC.idx
  have h1 := Int.emod_nonneg (C.rcount ρ ℓ i s) (by exact_mod_cast hm.ne' : (C.md ℓ i : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (C.rcount ρ ℓ i s) (by exact_mod_cast hm : (0 : ℤ) < C.md ℓ i)
  omega
theorem exc_iff (m a v e : ℕ) (ha : a < m) (hv : v < m) (he : e < m) :
    (a + m - v) % m = e ↔ v = (a + m - e) % m := by
  rw [mod_two_cases m (a + m - v) (by omega), mod_two_cases m (a + m - e) (by omega)]
  split_ifs <;> omega
theorem toRegs_mIII (hC : C.WF) (σ : ℤ) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ C.depth) (μ : MRegs) :
    toRegs C (mIII C σ ℓ μ) = C.stepIII σ ℓ (toRegs C μ) := by
  funext r
  cases r with
  | out ℓ' i s => rfl
  | hlp ℓ' i v s =>
    simp only [toRegs, mIII, VC.stepIII]
    by_cases hl : ℓ' = ℓ
    · subst hl
      by_cases hv : C.vec ℓ' i = true
      · simp [hv]
      · have hvf : C.vec ℓ' i = false := by simpa using hv
        by_cases hlive : C.Live ℓ' i s = true
        · have hi : i < C.size ℓ' := by simp [VC.Live] at hlive; exact hlive.1
          have hs : s = 0 := by simp [VC.Live, VC.lanes, hvf] at hlive; exact hlive.2
          subst hs
          obtain ⟨hm, hex, -⟩ := hC ℓ' h1 hℓ i hi
          by_cases hvm : v < C.md ℓ' i
          · have hid := idx_lt C (toRegs C μ) ℓ' i 0 hm
            have key := exc_iff (C.md ℓ' i) (C.idx (toRegs C μ) ℓ' i 0) v (C.ex ℓ' i) hid hvm hex
            simp only [hvf, hlive, hvm, hi, and_self, if_true, Bool.false_eq_true, if_false,
              true_and, not_false_eq_true]
            by_cases hj : v = (C.idx (toRegs C μ) ℓ' i 0 + C.md ℓ' i - C.ex ℓ' i) % C.md ℓ' i
            · have := key.2 hj
              rw [if_pos hj]
              simp only [VC.tbl, this]
              cases C.pol ℓ' i <;> simp <;> ring
            · rw [if_neg hj]
              have : ¬ (C.idx (toRegs C μ) ℓ' i 0 + C.md ℓ' i - v) % C.md ℓ' i = C.ex ℓ' i :=
                fun e => hj (key.1 e)
              simp only [VC.tbl, this]
              cases C.pol ℓ' i <;> simp <;> ring
          · simp [hvf, hvm]
        · have hlf : C.Live ℓ' i s = false := by simpa using hlive
          by_cases hc : C.vec ℓ' i = false ∧ s = 0 ∧ v < C.md ℓ' i
          · obtain ⟨-, hs, -⟩ := hc
            subst hs
            have hi : ¬ i < C.size ℓ' := by
              intro hi; simp [VC.Live, VC.lanes, hvf, hi] at hlf
            simp [hvf, hlf, hi]
          · simp [hlf, hc]
    · simp [hl]
theorem toRegs_mcook' (hC : C.WF) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (d : Bool) (μ : MRegs) :
    toRegs C (mcook C iv ℓ d μ) = C.cookA iv ℓ d (toRegs C μ) := by
  induction ℓ generalizing d μ with
  | zero => cases d <;> exact toRegs_mIn C iv _ μ
  | succ ℓ ih =>
    cases d
    · simp only [mcook, VC.cookA]
      rw [toRegs_mV, ih (by omega), toRegs_mIII C hC _ _ (by omega) hℓ, ih (by omega), toRegs_mI]
    · simp only [mcook, VC.cookA]
      rw [toRegs_mI, ih (by omega), toRegs_mIII C hC _ _ (by omega) hℓ, ih (by omega), toRegs_mV]
theorem idx_out_congr {μ μ' : MRegs} (ℓ i s : ℕ)
    (h : ∀ j t, μ (.out (ℓ - 1) j t) = μ' (.out (ℓ - 1) j t)) :
    C.idx (toRegs C μ) ℓ i s = C.idx (toRegs C μ') ℓ i s :=
  VC.idx_congr (C := C) ℓ i s (fun j t => h j t)
theorem mI_cancel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (σ : ℤ) (μ : MRegs) : mI C (-σ) ℓ (mI C σ ℓ μ) = μ := by
  funext n
  cases n with
  | out ℓ' i s =>
    have hg : C.idx (toRegs C (mI C σ ℓ μ)) ℓ i s = C.idx (toRegs C μ) ℓ i s :=
      idx_out_congr C ℓ i s (fun j t => by
        show (if ℓ - 1 = ℓ ∧ _ then _ else _) = _
        rw [if_neg (by omega)])
    have hh : ∀ v, toRegs C (mI C σ ℓ μ) (.hlp ℓ i v s) = toRegs C μ (.hlp ℓ i v s) := fun v => rfl
    simp only [mI] at hg hh ⊢
    rw [hg, hh]
    split_ifs <;> ring
  | hv => rfl
  | g => rfl
theorem mV_cancel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (σ : ℤ) (μ : MRegs) : mV C (-σ) ℓ (mV C σ ℓ μ) = μ := by
  funext n
  cases n with
  | out ℓ' i s =>
    have hg : C.idx (toRegs C (mV C σ ℓ μ)) ℓ i s = C.idx (toRegs C μ) ℓ i s :=
      idx_out_congr C ℓ i s (fun j t => by
        show (if ℓ - 1 = ℓ ∧ _ then _ else _) = _
        rw [if_neg (by omega)])
    have hh : ∀ v, toRegs C (mV C σ ℓ μ) (.hlp ℓ i v s) = toRegs C μ (.hlp ℓ i v s) := fun v => rfl
    simp only [mV] at hg hh ⊢
    rw [hg, hh]
    split_ifs <;> ring
  | hv => rfl
  | g => rfl
theorem mIII_cancel (ℓ : ℕ) (σ : ℤ) (μ : MRegs) : mIII C (-σ) ℓ (mIII C σ ℓ μ) = μ := by
  have hg : ∀ i s, C.idx (toRegs C (mIII C σ ℓ μ)) ℓ i s = C.idx (toRegs C μ) ℓ i s :=
    fun i s => idx_out_congr C ℓ i s (fun j t => rfl)
  funext n
  cases n with
  | out => rfl
  | hv ℓ' i v s =>
    simp only [mIII, hg]
    split_ifs <;> ring
  | g ℓ' i =>
    simp only [mIII]
    split_ifs <;> ring
theorem mIn_cancel (σ : ℤ) (μ : MRegs) : mIn C (-σ) iv (mIn C σ iv μ) = μ := by
  funext n
  cases n with
  | out ℓ' i s => simp only [mIn]; split_ifs <;> ring
  | hv => rfl
  | g => rfl
theorem mcook_inv_both (ℓ : ℕ) (μ : MRegs) :
    mcook C iv ℓ true (mcook C iv ℓ false μ) = μ ∧ mcook C iv ℓ false (mcook C iv ℓ true μ) = μ := by
  induction ℓ generalizing μ with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact mIn_cancel C iv 1 μ
    · have h := mIn_cancel C iv (-1) μ
      rw [neg_neg] at h
      exact h
  | succ ℓ ih =>
    constructor
    · simp only [mcook]
      rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, mV_cancel C (by omega), (ih _).2, mIII_cancel,
        (ih _).1, mI_cancel C (by omega)]
    · simp only [mcook]
      have e1 := mI_cancel C (ℓ := ℓ + 1) (by omega) (-1)
      have e2 := mIII_cancel C (ℓ + 1) (-1)
      have e3 := mV_cancel C (ℓ := ℓ + 1) (by omega) (-1)
      simp only [neg_neg] at e1 e2 e3
      rw [e1, (ih _).2, e2, (ih _).1, e3]
theorem rcount_dvd {ρ ρ' : Regs} (m : ℤ) (ℓ i s : ℕ)
    (h' : ∀ k, k < C.fanin ℓ i → ∀ t,
      m ∣ ρ' (.out (ℓ - 1) (C.src ℓ i k) t) - ρ (.out (ℓ - 1) (C.src ℓ i k) t)) :
    m ∣ C.rcount ρ' ℓ i s - C.rcount ρ ℓ i s := by
  unfold VC.rcount
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k hk
  have h := h' k (Finset.mem_range.mp hk)
  unfold VC.edgeReg
  split
  · split_ifs <;> exact h _
  · split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum (fun t _ => h _)
    · exact h _
  · exact h _
theorem idx_eq_of_dvd {ρ ρ' : Regs} (ℓ i s : ℕ)
    (h : ∀ k, k < C.fanin ℓ i → ∀ t, (C.md ℓ i : ℤ) ∣
      ρ' (.out (ℓ - 1) (C.src ℓ i k) t) - ρ (.out (ℓ - 1) (C.src ℓ i k) t)) :
    C.idx ρ ℓ i s = C.idx ρ' ℓ i s := by
  have h1 : C.rcount ρ ℓ i s ≡ C.rcount ρ' ℓ i s [ZMOD (C.md ℓ i : ℤ)] :=
    Int.modEq_iff_dvd.mpr (rcount_dvd C _ ℓ i s h)
  unfold VC.idx
  rw [h1]
theorem modOf_out (W κ ℓ i s : ℕ) :
    modOf C W κ (.out ℓ i s) = if C.vec ℓ i then 2 ^ κ else 2 ^ W := rfl
theorem hlp_cong (W κ : ℕ) {μ μ' : MRegs} (ℓ i v s : ℕ)
    (hA : ∀ n : MN, n.node = (ℓ, i) → μ n ≡ μ' n [ZMOD (modOf C W κ n : ℤ)]) :
    toRegs C μ (.hlp ℓ i v s) ≡ toRegs C μ' (.hlp ℓ i v s) [ZMOD (modOf C W κ (.out ℓ i s) : ℤ)] := by
  have ehv := hA (.hv ℓ i v s) rfl
  have eg := hA (.g ℓ i) rfl
  simp only [toRegs, modOf_out]
  simp only [modOf] at ehv eg
  by_cases hv : C.vec ℓ i = true
  · simp only [hv, if_true] at ehv ⊢
    simp only [hv, Bool.true_eq_false, false_and, if_false]
    exact_mod_cast ehv
  · have hvf : C.vec ℓ i = false := by simpa using hv
    simp only [hvf] at ehv ⊢
    simp only [Bool.false_eq_true, if_false] at ehv ⊢
    split_ifs
    · exact Int.ModEq.add ehv eg
    · exact ehv
def NodeHyp (W κ : ℕ) (ℓ i : ℕ) (μ μ' : MRegs) : Prop :=
  (∀ n : MN, n.node = (ℓ, i) → μ n ≡ μ' n [ZMOD (modOf C W κ n : ℤ)]) ∧
    (i < C.size ℓ → ∀ k, k < C.fanin ℓ i → ∀ t, (C.md ℓ i : ℤ) ∣
      μ' (.out (ℓ - 1) (C.src ℓ i k) t) - μ (.out (ℓ - 1) (C.src ℓ i k) t))
theorem live_size {ℓ i s : ℕ} (h : C.Live ℓ i s = true) : i < C.size ℓ := by
  simp [VC.Live] at h; exact h.1
theorem mI_node (W κ : ℕ) (σ : ℤ) (ℓ i : ℕ) {μ μ' : MRegs} (h : NodeHyp C W κ ℓ i μ μ')
    (n : MN) (hn : n.node = (ℓ, i)) :
    mI C σ ℓ μ n ≡ mI C σ ℓ μ' n [ZMOD (modOf C W κ n : ℤ)] := by
  cases n with
  | out ℓ' i' s =>
    simp only [MN.node, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    simp only [mI, true_and]
    split_ifs with hl
    · rw [idx_eq_of_dvd C (ρ := toRegs C μ) (ρ' := toRegs C μ') ℓ' i' s
        (fun k hk t => h.2 (live_size C hl) k hk t)]
      exact Int.ModEq.sub (h.1 _ rfl) (Int.ModEq.mul_left _ (hlp_cong C W κ _ _ _ _ h.1))
    · exact h.1 _ rfl
  | hv => exact h.1 _ hn
  | g => exact h.1 _ hn
theorem mV_node (W κ : ℕ) (σ : ℤ) (ℓ i : ℕ) {μ μ' : MRegs} (h : NodeHyp C W κ ℓ i μ μ')
    (n : MN) (hn : n.node = (ℓ, i)) :
    mV C σ ℓ μ n ≡ mV C σ ℓ μ' n [ZMOD (modOf C W κ n : ℤ)] := by
  cases n with
  | out ℓ' i' s =>
    simp only [MN.node, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    simp only [mV, true_and]
    split_ifs with hl
    · rw [idx_eq_of_dvd C (ρ := toRegs C μ) (ρ' := toRegs C μ') ℓ' i' s
        (fun k hk t => h.2 (live_size C hl) k hk t)]
      exact Int.ModEq.add (h.1 _ rfl) (Int.ModEq.mul_left _ (hlp_cong C W κ _ _ _ _ h.1))
    · exact h.1 _ rfl
  | hv => exact h.1 _ hn
  | g => exact h.1 _ hn
theorem mIII_node (W κ : ℕ) (σ : ℤ) (ℓ i : ℕ) {μ μ' : MRegs} (h : NodeHyp C W κ ℓ i μ μ')
    (n : MN) (hn : n.node = (ℓ, i)) :
    mIII C σ ℓ μ n ≡ mIII C σ ℓ μ' n [ZMOD (modOf C W κ n : ℤ)] := by
  cases n with
  | out => exact h.1 _ hn
  | hv ℓ' i' v s =>
    simp only [MN.node, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    by_cases hl : C.Live ℓ' i' s = true
    · have he := idx_eq_of_dvd C (ρ := toRegs C μ) (ρ' := toRegs C μ') ℓ' i' s
        (fun k hk t => h.2 (live_size C hl) k hk t)
      simp only [mIII, true_and, he]
      split_ifs
      all_goals first
        | exact Int.ModEq.add_right _ (h.1 _ rfl)
        | exact h.1 _ rfl
    · simp only [mIII, hl, false_and, and_false, if_false]
      exact h.1 _ rfl
  | g ℓ' i' =>
    simp only [mIII]
    split_ifs
    · exact Int.ModEq.add_right _ (h.1 _ hn)
    · exact h.1 _ hn
theorem mI_off (σ : ℤ) (ℓ : ℕ) (μ : MRegs) (n : MN) (hn : n.node.1 ≠ ℓ) : mI C σ ℓ μ n = μ n := by
  cases n with
  | out ℓ' i s => simp only [MN.node] at hn; simp [mI, hn]
  | hv => rfl
  | g => rfl
theorem mV_off (σ : ℤ) (ℓ : ℕ) (μ : MRegs) (n : MN) (hn : n.node.1 ≠ ℓ) : mV C σ ℓ μ n = μ n := by
  cases n with
  | out ℓ' i s => simp only [MN.node] at hn; simp [mV, hn]
  | hv => rfl
  | g => rfl
theorem mIII_off (σ : ℤ) (ℓ : ℕ) (μ : MRegs) (n : MN) (hn : n.node.1 ≠ ℓ) :
    mIII C σ ℓ μ n = μ n := by
  cases n with
  | out => rfl
  | hv ℓ' i v s => simp only [MN.node] at hn; simp [mIII, hn]
  | g ℓ' i => simp only [MN.node] at hn; simp [mIII, hn]
theorem mstep_off (k : Kind) (pos : Bool) (ℓ : ℕ) (μ : MRegs) (n : MN) (hn : n.node.1 ≠ ℓ) :
    mstep C k pos ℓ μ n = μ n := by
  cases k
  · exact mI_off C _ ℓ μ n hn
  · exact mIII_off C _ ℓ μ n hn
  · exact mV_off C _ ℓ μ n hn
theorem mstep_node (W κ : ℕ) (k : Kind) (pos : Bool) (ℓ i : ℕ) {μ μ' : MRegs}
    (h : NodeHyp C W κ ℓ i μ μ') (n : MN) (hn : n.node = (ℓ, i)) :
    mstep C k pos ℓ μ n ≡ mstep C k pos ℓ μ' n [ZMOD (modOf C W κ n : ℤ)] := by
  cases k
  · exact mI_node C W κ _ ℓ i h n hn
  · exact mIII_node C W κ _ ℓ i h n hn
  · exact mV_node C W κ _ ℓ i h n hn
theorem nodeHyp_of_cong (W κ : ℕ) (hd : DvdOK' C W κ) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ C.depth)
    {μ μ' : MRegs} (h : MCong C W κ μ μ') : NodeHyp C W κ ℓ i μ μ' := by
  refine ⟨fun n _ => h n, fun hi k hk t => ?_⟩
  have hm : (C.md ℓ i : ℤ) ∣ (modOf C W κ (.out (ℓ - 1) (C.src ℓ i k) t) : ℤ) := by
    rw [modOf_out]
    split_ifs with hv
    · exact_mod_cast hd.2.2 ℓ i k h1 hℓ hi hk hv
    · exact_mod_cast hd.2.1 ℓ i h1 hℓ hi
  exact Int.modEq_iff_dvd.mp ((h (.out (ℓ - 1) (C.src ℓ i k) t)).of_dvd hm)
theorem mI_cong (W κ : ℕ) (hd : DvdOK' C W κ) (σ : ℤ) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ C.depth)
    {μ μ' : MRegs} (h : MCong C W κ μ μ') : MCong C W κ (mI C σ ℓ μ) (mI C σ ℓ μ') := by
  intro n
  by_cases hn : n.node.1 = ℓ
  · exact mI_node C W κ σ ℓ n.node.2 (nodeHyp_of_cong C W κ hd ℓ _ h1 hℓ h) n (Prod.ext hn rfl)
  · rw [mI_off C σ ℓ μ n hn, mI_off C σ ℓ μ' n hn]; exact h n
theorem mV_cong (W κ : ℕ) (hd : DvdOK' C W κ) (σ : ℤ) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ C.depth)
    {μ μ' : MRegs} (h : MCong C W κ μ μ') : MCong C W κ (mV C σ ℓ μ) (mV C σ ℓ μ') := by
  intro n
  by_cases hn : n.node.1 = ℓ
  · exact mV_node C W κ σ ℓ n.node.2 (nodeHyp_of_cong C W κ hd ℓ _ h1 hℓ h) n (Prod.ext hn rfl)
  · rw [mV_off C σ ℓ μ n hn, mV_off C σ ℓ μ' n hn]; exact h n
theorem mIII_cong (W κ : ℕ) (hd : DvdOK' C W κ) (σ : ℤ) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ C.depth)
    {μ μ' : MRegs} (h : MCong C W κ μ μ') : MCong C W κ (mIII C σ ℓ μ) (mIII C σ ℓ μ') := by
  intro n
  by_cases hn : n.node.1 = ℓ
  · exact mIII_node C W κ σ ℓ n.node.2 (nodeHyp_of_cong C W κ hd ℓ _ h1 hℓ h) n (Prod.ext hn rfl)
  · rw [mIII_off C σ ℓ μ n hn, mIII_off C σ ℓ μ' n hn]; exact h n
theorem mIn_cong' (W κ : ℕ) (σ : ℤ) {μ μ' : MRegs} (h : MCong C W κ μ μ') :
    MCong C W κ (mIn C σ iv μ) (mIn C σ iv μ') := by
  intro n
  cases n with
  | out ℓ' i s =>
    simp only [mIn]
    split_ifs
    · exact Int.ModEq.add_right _ (h _)
    · exact Int.ModEq.add_right _ (h _)
    · exact h _
  | hv => exact h _
  | g => exact h _
theorem mcook_cong' (W κ : ℕ) (hd : DvdOK' C W κ) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth)
    (d : Bool) {μ μ' : MRegs} (h : MCong C W κ μ μ') :
    MCong C W κ (mcook C iv ℓ d μ) (mcook C iv ℓ d μ') := by
  induction ℓ generalizing d μ μ' with
  | zero => cases d <;> exact mIn_cong' C iv W κ _ h
  | succ ℓ ih =>
    cases d
    · simp only [mcook]
      exact mV_cong C W κ hd _ _ (by omega) hℓ (ih (by omega) _ (mIII_cong C W κ hd _ _ (by omega)
        hℓ (ih (by omega) _ (mI_cong C W κ hd _ _ (by omega) hℓ h))))
    · simp only [mcook]
      exact mI_cong C W κ hd _ _ (by omega) hℓ (ih (by omega) _ (mIII_cong C W κ hd _ _ (by omega)
        hℓ (ih (by omega) _ (mV_cong C W κ hd _ _ (by omega) hℓ h))))
end
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
section
variable (C : VC) (iv : ℕ → ℕ → Bool)
def DvdOK (C : VC) (W κ : ℕ) : Prop :=
  κ ≤ W ∧ (∀ ℓ i, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → C.md ℓ i ∣ 2 ^ W) ∧
    ∀ ℓ i k, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → k < C.fanin ℓ i →
      C.vec (ℓ - 1) (C.src ℓ i k) = true → C.md ℓ i ∣ 2 ^ κ
theorem toRegs_mcook (hC : C.WF) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (d : Bool) (μ : MRegs) :
    toRegs C (mcook C iv ℓ d μ) = C.cookA iv ℓ d (toRegs C μ) := by
  exact toRegs_mcook' C iv hC ℓ hℓ d μ
theorem mcook_inv (hC : C.WF) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (μ : MRegs) :
    mcook C iv ℓ true (mcook C iv ℓ false μ) = μ := by
  exact (mcook_inv_both C iv ℓ μ).1
theorem mcook_out (hC : C.WF) (μ : MRegs) (i s : ℕ) (hl : C.Live C.depth i s = true) :
    mcook C iv C.depth false μ (.out C.depth i s) =
      μ (.out C.depth i s) + (if C.valAt iv C.depth i s then 1 else 0) := by
  have e := congrFun (toRegs_mcook' C iv hC C.depth le_rfl false μ) (.out C.depth i s)
  rw [VC.cookA_out C hC iv C.depth le_rfl] at e
  rw [hl, Bool.true_and] at e
  exact e
theorem mcong_refl (W κ : ℕ) (μ : MRegs) : MCong C W κ μ μ := fun _ => Int.ModEq.refl _
theorem mcong_symm (W κ : ℕ) {μ μ' : MRegs} (h : MCong C W κ μ μ') : MCong C W κ μ' μ :=
  fun n => (h n).symm
theorem mcong_trans (W κ : ℕ) {μ μ' μ'' : MRegs} (h : MCong C W κ μ μ')
    (h' : MCong C W κ μ' μ'') : MCong C W κ μ μ'' := fun n => (h n).trans (h' n)
theorem mstep_cong (W κ : ℕ) (hd : DvdOK C W κ) (k : Kind) (pos : Bool) (ℓ : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ C.depth) {μ μ' : MRegs} (h : MCong C W κ μ μ') :
    MCong C W κ (mstep C k pos ℓ μ) (mstep C k pos ℓ μ') := by
  cases k
  · exact mI_cong C W κ hd _ ℓ h1 hℓ h
  · exact mIII_cong C W κ hd _ ℓ h1 hℓ h
  · exact mV_cong C W κ hd _ ℓ h1 hℓ h
theorem mIn_cong (W κ : ℕ) (σ : ℤ) {μ μ' : MRegs} (h : MCong C W κ μ μ') :
    MCong C W κ (mIn C σ iv μ) (mIn C σ iv μ') := by
  exact mIn_cong' C iv W κ σ h
theorem mcook_cong (W κ : ℕ) (hC : C.WF) (hd : DvdOK C W κ) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth)
    (d : Bool) {μ μ' : MRegs} (h : MCong C W κ μ μ') :
    MCong C W κ (mcook C iv ℓ d μ) (mcook C iv ℓ d μ') := by
  exact mcook_cong' C iv W κ hd ℓ hℓ d h
def updTo (k : Kind) (pos : Bool) (ℓ m : ℕ) (μ0 : MRegs) : MRegs := fun n =>
  if n.node.1 = ℓ ∧ n.node.2 < m then mstep C k pos ℓ μ0 n else μ0 n
theorem updTo_zero (k : Kind) (pos : Bool) (ℓ : ℕ) (μ0 : MRegs) :
    updTo C k pos ℓ 0 μ0 = μ0 := by
  funext n; simp [updTo]
theorem updTo_succ (W κ : ℕ) (hd : DvdOK C W κ) (k : Kind) (pos : Bool) (ℓ m : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ C.depth) (μ0 μ : MRegs) (h : MCong C W κ μ (updTo C k pos ℓ m μ0)) :
    MCong C W κ (mnode C k pos ℓ m μ) (updTo C k pos ℓ (m + 1) μ0) := by
  intro n
  by_cases hn : n.node = (ℓ, m)
  · have e1 : mnode C k pos ℓ m μ n = mstep C k pos ℓ μ n := by simp [mnode, hn]
    have e2 : updTo C k pos ℓ (m + 1) μ0 n = mstep C k pos ℓ μ0 n := by simp [updTo, hn]
    rw [e1, e2]
    refine mstep_node C W κ k pos ℓ m ⟨fun n' hn' => ?_, fun hi j hj t => ?_⟩ n hn
    · have := h n'
      have e3 : updTo C k pos ℓ m μ0 n' = μ0 n' := by simp [updTo, hn']
      rwa [e3] at this
    · have hmd : (C.md ℓ m : ℤ) ∣ (modOf C W κ (.out (ℓ - 1) (C.src ℓ m j) t) : ℤ) := by
        rw [modOf_out]
        split_ifs with hv
        · exact_mod_cast hd.2.2 ℓ m j h1 hℓ hi hj hv
        · exact_mod_cast hd.2.1 ℓ m h1 hℓ hi
      have := h (.out (ℓ - 1) (C.src ℓ m j) t)
      have e3 : updTo C k pos ℓ m μ0 (.out (ℓ - 1) (C.src ℓ m j) t) =
          μ0 (.out (ℓ - 1) (C.src ℓ m j) t) := by
        simp only [updTo, MN.node, show ℓ - 1 ≠ ℓ by omega, false_and, if_false]
      rw [e3] at this
      exact Int.modEq_iff_dvd.mp (this.of_dvd hmd)
  · have e1 : mnode C k pos ℓ m μ n = μ n := by simp [mnode, hn]
    have e2 : updTo C k pos ℓ (m + 1) μ0 n = updTo C k pos ℓ m μ0 n := by
      simp only [updTo]
      by_cases hl : n.node.1 = ℓ
      · have : n.node.2 ≠ m := fun e => hn (Prod.ext hl e)
        by_cases hlt : n.node.2 < m
        · rw [if_pos ⟨hl, by omega⟩, if_pos ⟨hl, hlt⟩]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    rw [e1, e2]; exact h n
theorem updTo_full (k : Kind) (pos : Bool) (ℓ m : ℕ) (hm : C.size ℓ ≤ m) (μ0 : MRegs) :
    updTo C k pos ℓ m μ0 = mstep C k pos ℓ μ0 := by
  funext n
  simp only [updTo]
  split_ifs with hn
  · rfl
  · by_cases hl : n.node.1 = ℓ
    · have hge : C.size ℓ ≤ n.node.2 := by omega
      symm
      cases k <;> cases n <;> simp_all [mstep, mI, mV, mIII, MN.node, VC.Live] <;> omega
    · exact (mstep_off C k pos ℓ μ0 n hl).symm
def inTo (σ : ℤ) (m : ℕ) (μ0 : MRegs) : MRegs := fun n =>
  if n.node.1 = 0 ∧ n.node.2 < m then mIn C σ iv μ0 n else μ0 n
theorem inTo_zero (σ : ℤ) (μ0 : MRegs) : inTo C iv σ 0 μ0 = μ0 := by
  funext n; simp [inTo]
theorem inTo_full (σ : ℤ) (m : ℕ) (hm : C.size 0 ≤ m) (μ0 : MRegs) :
    inTo C iv σ m μ0 = mIn C σ iv μ0 := by
  funext n
  simp only [inTo]
  split_ifs with hn
  · rfl
  · cases n <;> simp_all [mIn, MN.node, VC.Live] <;> omega
end
end EV
end CS494S
end


