-- Prove2me | Definitions.hex_59.hex_73.Def_CS494X_S2
-- name    : CS494X_S2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:47:41.624989+00:00
-- url     : https://prove2.me/theorems/59738e84-4e51-5bb3-b8f4-2820684c2405
-- title:
--   Catalytic sorting machine library, part S2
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

import Definitions.hex_24.hex_33.Def_CS494X_S1

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace CS494S.Sort
open CatalyticSorting494.Sorting CS494S.Cmp
namespace Prm
variable (p : Prm)
theorem lst_lt (kd : ℕ) (h : lst kd ≠ 0) : kd < 27 := by
  by_contra h'
  unfold lst at h
  split at h <;> omega
theorem src_kpos (hp : p.Ok) (Y : ℕ → ℕ) (v : ℕ → ℕ → Bool) (hH : p.Hold0 Y v) (r w s : ℕ)
    (hr : r < p.N) (hw : w < p.P) (hs : s < p.W) :
    p.vc.edgeVal (isVec (p.kOf (p.kpos r w))) (v (p.kpos r w)) .al s =
      ((Y r).testBit (w * p.W + s)).toNat := by
  have hX : w < p.X := lt_of_lt_of_le hw hp.P_le
  rw [p.kpos_eq, p.kOf_enc _ _ _ _ _ (by norm_num) (Nat.mod_lt _ p.g_pos) p.g_pos hX]
  simp only [VC.edgeVal, isVec, beq_self_eq_true, Bool.true_or, if_true]
  rw [← p.kpos_eq, hH r w s hr hw hs]
theorem wire_lt' (hp : p.Ok) (j : ℕ) (hj : j < 4 ^ p.K) (G a : ℕ) (hG : G < p.NGr) (ha : a < p.g) :
    Net.wire p.c0 p.K j (G * p.g + a) < p.N :=
  Net.wire_lt p.c0 p.K j _ hp.c0_ge hj (p.pos_lt G a hp.c0_le hG ha)
theorem hold_st1 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (Y : ℕ → ℕ) (j : ℕ) (hj : j < 4 ^ p.K)
    (hH : p.Hold0 Y (p.vc.valAt iv (19 * j))) :
    p.Hold (fun r => Y (Net.wire p.c0 p.K j r)) 1 (p.vc.valAt iv (19 * j + 1)) := by
  intro kd h1 h2
  have hkd : kd < 27 := Prm.lst_lt kd (by omega)
  interval_cases kd <;> simp only [stg, lst] at h1 h2 <;> try omega
  · 
    intro G a b x s hG ha hb hv hs
    have hx := p.valid_x hp _ _ _ hv
    rw [p.val_gate, p.gate_comp j 1 0 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx
      (by decide) hv]
    simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [evalG, compGate, if_true, copyG, Finset.sum_range_one]
    rw [p.src_kpos hp Y _ hH _ _ _ (p.wire_lt' hp j hj G a hG ha) hv.2 (hs rfl)]
    simp only [sem]
    generalize (Y _).testBit _ = c
    cases c <;> rfl
  · 
    intro G a b x s hG ha hb hv hs
    have hx := p.valid_x hp _ _ _ hv
    rw [p.val_gate, p.gate_comp j 1 1 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx
      (by decide) hv]
    simp only [validB, decide_eq_true_eq] at hv
    simp only [evalG, compGate, xorG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ↓reduceIte, one_ne_zero]
    rw [p.src_kpos hp Y _ hH _ _ _ (p.wire_lt' hp j hj G a hG ha) hv (hs rfl),
      p.src_kpos hp Y _ hH _ _ _ (p.wire_lt' hp j hj G b hG hb) hv (hs rfl), xor2_tbl]
    rfl
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
namespace CS494S.Sort
open CatalyticSorting494.Sorting CS494S.Cmp
namespace Prm
variable (p : Prm)
theorem xk_lt (x k : ℕ) (hx : x < p.Q) (hk : k < p.Q) : x * p.Q + k < p.P := by
  unfold P; nlinarith
theorem kq_lt (k x : ℕ) (hk : k < p.Q) (hx : x < p.Q) : k * p.Q + x < p.P := by
  unfold P; nlinarith
theorem div_lt (x : ℕ) (hx : x < p.P) : x / p.Q < p.Q :=
  Nat.div_lt_of_lt_mul (by unfold P at hx; exact hx)
theorem sem_kq_7 (R : ℕ → ℕ) (G a b k x s : ℕ) (hx : x < p.Q) :
    p.sem R 7 G a b (k * p.Q + x) s = Cmp.A p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) k x := by
  simp only [sem, (dm k p.Q x hx).1, (dm k p.Q x hx).2]
theorem sem_kq_8 (R : ℕ → ℕ) (G a b k x s : ℕ) (hx : x < p.Q) :
    p.sem R 8 G a b (k * p.Q + x) s = Cmp.AX p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) k x s := by
  simp only [sem, (dm k p.Q x hx).1, (dm k p.Q x hx).2]
theorem sem_kq_9 (R : ℕ → ℕ) (G a b k x s : ℕ) (hx : x < p.Q) :
    p.sem R 9 G a b (k * p.Q + x) s = Cmp.AD p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) k x s := by
  simp only [sem, (dm k p.Q x hx).1, (dm k p.Q x hx).2]
theorem sg_eq (hp : p.Ok) (R : ℕ → ℕ) (G a b : ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W)) (x s : ℕ) :
    decide (cnt p.Q (fun k => p.sem R 3 G a b k 0) = 0) = p.sem R 5 G a b x s := by
  have hW : 0 < p.W := by have := hp.W_ge; omega
  have hQ := p.Q_pos
  simp only [sem]
  rw [decide_eq_decide, cnt_eq_zero]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < p.P * p.W
    · have hiw : i / p.W < p.Q * p.Q := by
        apply Nat.div_lt_of_lt_mul; unfold P at hi; rw [Nat.mul_comm]; exact hi
      have h1 := h (i / p.W / p.Q) (Nat.div_lt_of_lt_mul hiw)
      have h2 : Cmp.DD p.W (R (G * p.g + a)) (R (G * p.g + b)) (i / p.W) = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have : Cmp.SG p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) (i / p.W / p.Q) = true := by
          unfold Cmp.SG; rw [bor_iff]
          refine ⟨i / p.W % p.Q, Nat.mod_lt _ hQ, ?_⟩
          rw [Nat.div_add_mod']; exact hc
        rw [this] at h1; exact absurd h1 (by simp)
      have h3 : Cmp.dd p.W (R (G * p.g + a)) (R (G * p.g + b)) (i / p.W) (i % p.W) = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have : Cmp.DD p.W (R (G * p.g + a)) (R (G * p.g + b)) (i / p.W) = true := by
          unfold Cmp.DD; rw [bor_iff]; exact ⟨i % p.W, Nat.mod_lt _ hW, hc⟩
        rw [this] at h2; exact absurd h2 (by simp)
      unfold Cmp.dd Cmp.bit at h3
      rw [Nat.div_add_mod'] at h3
      cases h4 : (R (G * p.g + a)).testBit i <;> cases h5 : (R (G * p.g + b)).testBit i <;>
        simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hR _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hR _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro h k _
    rw [h]
    apply Bool.eq_false_iff.2
    intro hc
    unfold Cmp.SG at hc
    rw [bor_iff] at hc
    obtain ⟨q, _, hq⟩ := hc
    unfold Cmp.DD at hq
    rw [bor_iff] at hq
    obtain ⟨t, _, ht⟩ := hq
    simp [Cmp.dd] at ht
theorem cmp_eq (hp : p.Ok) (R : ℕ → ℕ) (G a b : ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W)) (x s : ℕ) :
    decide (cnt p.W (fun k => p.sem R 23 G a b k 0) % 2 = 1) = p.sem R 24 G a b x s := by
  show Cmp.cmpOut p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) = _
  rw [cmpOut_eq p.W p.Q _ _ (by have := hp.W_ge; omega) p.Q_pos (hR _) (hR _)]
  rfl
theorem eq_tbl (R : ℕ → ℕ) (G a b x s : ℕ) (ha : a < p.g) (hb : b < p.g) :
    (decide ((cnt p.g (fun k => p.sem R 24 G a k 0 0) + cnt a (fun k => p.sem R 5 G a k 0 0)) %
      (2 * p.g) = b) != false) = p.sem R 25 G a b x s := by
  have hsr : cnt p.g (fun k => p.sem R 24 G a k 0 0) + cnt a (fun k => p.sem R 5 G a k 0 0) =
      srank p.g (fun c => R (G * p.g + c)) a := rfl
  rw [hsr, exact_tbl _ _ _ (by have := srank_lt p.g (fun c => R (G * p.g + c)) a ha; omega)]
  rfl
theorem c2 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 1 (p.vc.valAt iv (19 * j + 1))) :
    p.KH R 2 (p.vc.valAt iv (19 * j + 1 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 1 + 1 = 19 * j + 2 by ring,
    p.gate_comp j 2 2 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, orSumG, Finset.sum_range_one]
  rw [p.src_sum hp R 1 _ (hH 1 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s, ← cnt_eq_sum,
    or_tbl _ _ (by unfold MW; exact lt_of_le_of_lt (cnt_le _ _) (Nat.lt_pow_succ_log_self (by norm_num) _))]
  rfl
theorem c3 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 2 (p.vc.valAt iv (19 * j + 2))) :
    p.KH R 3 (p.vc.valAt iv (19 * j + 2 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 2 + 1 = 19 * j + 3 by ring,
    p.gate_comp j 3 3 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, orG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 2 _ (hH 2 (by decide) (by decide)) rfl G a b (x * p.Q + k) hG ha hb
    (by simp [validB]; exact p.xk_lt x k hv (Finset.mem_range.1 hk)) s), ← cnt_eq_sum,
    or_tbl _ _ (by have := cnt_le p.Q (fun k => p.sem R 2 G a b (x * p.Q + k) 0); have := p.Q_pos; omega)]
  rfl
theorem c4 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 3 (p.vc.valAt iv (19 * j + 3))) :
    p.KH R 4 (p.vc.valAt iv (19 * j + 3 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 3 + 1 = 19 * j + 4 by ring,
    p.gate_comp j 4 4 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, norG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 3 _ (hH 3 (by decide) (by decide)) rfl G a b (x + 1 + k) hG ha hb
    (by simp [validB]; have := Finset.mem_range.1 hk; omega) s)]
  have e := cnt_shift p.Q x (fun i => p.sem R 3 G a b i 0)
  rw [← e, nor_tbl _ _ (by have := cnt_le p.Q (fun i => decide (x < i) && p.sem R 3 G a b i 0); have := p.Q_pos; omega)]
  rfl
theorem c5 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 3 (p.vc.valAt iv (19 * j + 3))) :
    p.KH R 5 (p.vc.valAt iv (19 * j + 3 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 3 + 1 = 19 * j + 4 by ring,
    p.gate_comp j 4 5 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, norG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 3 _ (hH 3 (by decide) (by decide)) rfl G a b k hG ha hb
    (by simp [validB]; exact Finset.mem_range.1 hk) s), ← cnt_eq_sum,
    nor_tbl _ _ (by have := cnt_le p.Q (fun k => p.sem R 3 G a b k 0); have := p.Q_pos; omega)]
  exact p.sg_eq hp R G a b hR x s
theorem c6 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 4 (p.vc.valAt iv (19 * j + 4))) :
    p.KH R 6 (p.vc.valAt iv (19 * j + 4 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 4 + 1 = 19 * j + 5 by ring,
    p.gate_comp j 5 6 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 3 _ (hH 3 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s,
    p.src_item hp R 4 _ (hH 4 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s, and_tbl]
  rfl
theorem c7 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 5 (p.vc.valAt iv (19 * j + 5))) :
    p.KH R 7 (p.vc.valAt iv (19 * j + 5 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 5 + 1 = 19 * j + 6 by ring,
    p.gate_comp j 6 7 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 6 _ (hH 6 (by decide) (by decide)) rfl G a b (x / p.Q) hG ha hb (by simp [validB]; exact p.div_lt x hv) s,
    p.src_item hp R 2 _ (hH 2 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s, and_tbl]
  simp only [sem, Cmp.A, Nat.div_add_mod']
theorem c8 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 5 (p.vc.valAt iv (19 * j + 5))) :
    p.KH R 8 (p.vc.valAt iv (19 * j + 5 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 5 + 1 = 19 * j + 6 by ring,
    p.gate_comp j 6 8 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 6 _ (hH 6 (by decide) (by decide)) rfl G a b (x / p.Q) hG ha hb (by simp [validB]; exact p.div_lt x hv) s,
    p.src_vec hp R 0 _ (hH 0 (by decide) (by decide)) rfl G a 0 x hG ha p.g_pos (by simp [validB, hv]) s (hs rfl), and_tbl]
  simp only [sem, Cmp.AX, Cmp.bit, Nat.div_add_mod']
theorem c9 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 5 (p.vc.valAt iv (19 * j + 5))) :
    p.KH R 9 (p.vc.valAt iv (19 * j + 5 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 5 + 1 = 19 * j + 6 by ring,
    p.gate_comp j 6 9 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 6 _ (hH 6 (by decide) (by decide)) rfl G a b (x / p.Q) hG ha hb (by simp [validB]; exact p.div_lt x hv) s,
    p.src_vec hp R 1 _ (hH 1 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s (hs rfl), and_tbl]
  simp only [sem, Cmp.AD, Nat.div_add_mod']
theorem c10 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 6 (p.vc.valAt iv (19 * j + 6))) :
    p.KH R 10 (p.vc.valAt iv (19 * j + 6 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 6 + 1 = 19 * j + 7 by ring,
    p.gate_comp j 7 10 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, xorG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 7 _ (hH 7 (by decide) (by decide)) rfl G a b (k * p.Q + x) hG ha hb
    (by simp [validB]; exact p.kq_lt k x (Finset.mem_range.1 hk) hv) s), ← cnt_eq_sum, xor_tbl,
    cnt_congr _ _ (fun γ => Cmp.A p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) γ x)
      (fun k hk => p.sem_kq_7 R G a b k x 0 hv)]
  rfl
theorem c11 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 6 (p.vc.valAt iv (19 * j + 6))) :
    p.KH R 11 (p.vc.valAt iv (19 * j + 6 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 6 + 1 = 19 * j + 7 by ring,
    p.gate_comp j 7 11 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, xorG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_vec hp R 8 _ (hH 8 (by decide) (by decide)) rfl G a b (k * p.Q + x) hG ha hb
    (by simp [validB]; exact p.kq_lt k x (Finset.mem_range.1 hk) hv) s (hs rfl)), ← cnt_eq_sum, xor_tbl,
    cnt_congr _ _ (fun γ => Cmp.AX p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) γ x s)
      (fun k hk => p.sem_kq_8 R G a b k x s hv)]
  rfl
theorem c12 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 6 (p.vc.valAt iv (19 * j + 6))) :
    p.KH R 12 (p.vc.valAt iv (19 * j + 6 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 6 + 1 = 19 * j + 7 by ring,
    p.gate_comp j 7 12 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, xorG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_vec hp R 9 _ (hH 9 (by decide) (by decide)) rfl G a b (k * p.Q + x) hG ha hb
    (by simp [validB]; exact p.kq_lt k x (Finset.mem_range.1 hk) hv) s (hs rfl)), ← cnt_eq_sum, xor_tbl,
    cnt_congr _ _ (fun γ => Cmp.AD p.W p.Q (R (G * p.g + a)) (R (G * p.g + b)) γ x s)
      (fun k hk => p.sem_kq_9 R G a b k x s hv)]
  rfl
theorem c13 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 7 (p.vc.valAt iv (19 * j + 7))) :
    p.KH R 13 (p.vc.valAt iv (19 * j + 7 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 7 + 1 = 19 * j + 8 by ring,
    p.gate_comp j 8 13 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, norG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 10 _ (hH 10 (by decide) (by decide)) rfl G a b (x + 1 + k) hG ha hb
    (by simp [validB]; have := Finset.mem_range.1 hk; omega) s)]
  have e := cnt_shift p.Q x (fun i => p.sem R 10 G a b i 0)
  rw [← e, nor_tbl _ _ (by have := cnt_le p.Q (fun i => decide (x < i) && p.sem R 10 G a b i 0); have := p.Q_pos; omega)]
  rfl
theorem c14 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 8 (p.vc.valAt iv (19 * j + 8))) :
    p.KH R 14 (p.vc.valAt iv (19 * j + 8 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 8 + 1 = 19 * j + 9 by ring,
    p.gate_comp j 9 14 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 10 _ (hH 10 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s,
    p.src_item hp R 13 _ (hH 13 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s, and_tbl]
  rfl
theorem c15 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 9 (p.vc.valAt iv (19 * j + 9))) :
    p.KH R 15 (p.vc.valAt iv (19 * j + 9 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 9 + 1 = 19 * j + 10 by ring,
    p.gate_comp j 10 15 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 14 _ (hH 14 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s,
    p.src_vec hp R 11 _ (hH 11 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s (hs rfl), and_tbl]
  rfl
theorem c16 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 9 (p.vc.valAt iv (19 * j + 9))) :
    p.KH R 16 (p.vc.valAt iv (19 * j + 9 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 9 + 1 = 19 * j + 10 by ring,
    p.gate_comp j 10 16 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 14 _ (hH 14 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s,
    p.src_vec hp R 12 _ (hH 12 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s (hs rfl), and_tbl]
  rfl
theorem c17 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 10 (p.vc.valAt iv (19 * j + 10))) :
    p.KH R 17 (p.vc.valAt iv (19 * j + 10 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 10 + 1 = 19 * j + 11 by ring,
    p.gate_comp j 11 17 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, xorG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_vec hp R 15 _ (hH 15 (by decide) (by decide)) rfl G a b k hG ha hb
    (by simp [validB]; exact Finset.mem_range.1 hk) s (hs rfl)), ← cnt_eq_sum, xor_tbl]
  rfl
theorem c18 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 10 (p.vc.valAt iv (19 * j + 10))) :
    p.KH R 18 (p.vc.valAt iv (19 * j + 10 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 10 + 1 = 19 * j + 11 by ring,
    p.gate_comp j 11 18 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, xorG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_vec hp R 16 _ (hH 16 (by decide) (by decide)) rfl G a b k hG ha hb
    (by simp [validB]; exact Finset.mem_range.1 hk) s (hs rfl)), ← cnt_eq_sum, xor_tbl]
  rfl
theorem c19 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 11 (p.vc.valAt iv (19 * j + 11))) :
    p.KH R 19 (p.vc.valAt iv (19 * j + 11 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 11 + 1 = 19 * j + 12 by ring,
    p.gate_comp j 12 19 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, laneG, Finset.sum_range_one]
  rw [p.src_lane hp R 17 _ (hH 17 (by decide) (by decide)) rfl G a b 0 hG ha hb (by simp [validB]) x s hv, lane_tbl]
  rfl
theorem c20 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 11 (p.vc.valAt iv (19 * j + 11))) :
    p.KH R 20 (p.vc.valAt iv (19 * j + 11 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 11 + 1 = 19 * j + 12 by ring,
    p.gate_comp j 12 20 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, laneG, Finset.sum_range_one]
  rw [p.src_lane hp R 18 _ (hH 18 (by decide) (by decide)) rfl G a b 0 hG ha hb (by simp [validB]) x s hv, lane_tbl]
  rfl
theorem c21 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 12 (p.vc.valAt iv (19 * j + 12))) :
    p.KH R 21 (p.vc.valAt iv (19 * j + 12 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 12 + 1 = 19 * j + 13 by ring,
    p.gate_comp j 13 21 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, norG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 20 _ (hH 20 (by decide) (by decide)) rfl G a b (x + 1 + k) hG ha hb
    (by simp [validB]; have := Finset.mem_range.1 hk; omega) s)]
  have e := cnt_shift p.W x (fun i => p.sem R 20 G a b i 0)
  rw [← e, nor_tbl _ _ (by have := cnt_le p.W (fun i => decide (x < i) && p.sem R 20 G a b i 0); have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.W; unfold MW; omega)]
  rfl
theorem c22 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 13 (p.vc.valAt iv (19 * j + 13))) :
    p.KH R 22 (p.vc.valAt iv (19 * j + 13 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 13 + 1 = 19 * j + 14 by ring,
    p.gate_comp j 14 22 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 20 _ (hH 20 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s,
    p.src_item hp R 21 _ (hH 21 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s, and_tbl]
  rfl
theorem c23 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 14 (p.vc.valAt iv (19 * j + 14))) :
    p.KH R 23 (p.vc.valAt iv (19 * j + 14 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 14 + 1 = 19 * j + 15 by ring,
    p.gate_comp j 15 23 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 22 _ (hH 22 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s,
    p.src_item hp R 19 _ (hH 19 (by decide) (by decide)) rfl G a b x hG ha hb (by simp [validB, hv]) s, and_tbl]
  rfl
theorem c24 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 15 (p.vc.valAt iv (19 * j + 15))) :
    p.KH R 24 (p.vc.valAt iv (19 * j + 15 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 15 + 1 = 19 * j + 16 by ring,
    p.gate_comp j 16 24 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, xorG]
  rw [Finset.sum_congr rfl (fun k hk => p.src_item hp R 23 _ (hH 23 (by decide) (by decide)) rfl G a b k hG ha hb
    (by simp [validB]; exact Finset.mem_range.1 hk) s), ← cnt_eq_sum, xor_tbl]
  exact p.cmp_eq hp R G a b hR x s
theorem c25 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 16 (p.vc.valAt iv (19 * j + 16))) :
    p.KH R 25 (p.vc.valAt iv (19 * j + 16 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 16 + 1 = 19 * j + 17 by ring,
    p.gate_comp j 17 25 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, exactG]
  rw [Finset.sum_range_add,
    Finset.sum_congr (s₁ := Finset.range p.g) rfl (g := fun k => (p.sem R 24 G a k 0 0).toNat)
      (fun k hk => ?_),
    Finset.sum_congr (s₁ := Finset.range a) rfl (g := fun k => (p.sem R 5 G a k 0 0).toNat)
      (fun k hk => ?_)]
  · rw [← cnt_eq_sum, ← cnt_eq_sum]
    exact p.eq_tbl R G a b x s ha hb
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]
    exact p.src_item hp R 5 _ (hH 5 (by decide) (by decide)) rfl G a k 0 hG ha
      (by have := Finset.mem_range.1 hk; omega) (by simp [validB]) s
  · rw [if_pos (Finset.mem_range.1 hk)]
    exact p.src_item hp R 24 _ (hH 24 (by decide) (by decide)) rfl G a k 0 hG ha (Finset.mem_range.1 hk)
      (by simp [validB]) s
theorem c26 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold R 17 (p.vc.valAt iv (19 * j + 17))) :
    p.KH R 26 (p.vc.valAt iv (19 * j + 17 + 1)) := by
  intro G a b x s hG ha hb hv hs
  have hx := p.valid_x hp _ _ _ hv
  rw [p.val_gate, show 19 * j + 17 + 1 = 19 * j + 18 by ring,
    p.gate_comp j 18 26 G a b x (by norm_num) (by norm_num) hj (by norm_num) ha hb hx (by decide) hv]
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp only [evalG, compGate, andG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ↓reduceIte, one_ne_zero]
  rw [p.src_item hp R 25 _ (hH 25 (by decide) (by decide)) rfl G a b 0 hG ha hb (by simp [validB]) s,
    p.src_vec hp R 0 _ (hH 0 (by decide) (by decide)) rfl G a 0 x hG ha p.g_pos (by simp [validB, hv]) s (hs rfl), and_tbl]
  rfl
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
namespace CS494S.Sort
open CatalyticSorting494.Sorting CS494S.Cmp
namespace Prm
variable (p : Prm)
theorem kpos_dec (hp : p.Ok) (r w : ℕ) (hw : w < p.X) :
    p.kOf (p.kpos r w) = 0 ∧ p.bOf (p.kpos r w) = 0 ∧ p.xOf (p.kpos r w) = w ∧
      p.GOf (p.kpos r w) = r / p.g ∧ p.aOf (p.kpos r w) = r % p.g := by
  have ha := Nat.mod_lt r p.g_pos
  exact ⟨p.kOf_enc _ _ _ _ _ (by norm_num) ha p.g_pos hw, p.bOf_enc _ _ _ _ _ p.g_pos hw,
    p.xOf_enc _ _ _ _ _ hw, p.GOf_enc _ _ _ _ _ (by norm_num) ha p.g_pos hw,
    p.aOf_enc _ _ _ _ _ ha p.g_pos hw⟩
theorem div_g_lt (hp : p.Ok) (r : ℕ) (hr : r < p.N) : r / p.g < p.NGr := by
  rw [p.N_eq hp.c0_le] at hr
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
theorem hold_st19 (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (j : ℕ) (hj : j < 4 ^ p.K)
    (hH : p.Hold R 18 (p.vc.valAt iv (19 * j + 18))) :
    p.Hold0 (Net.gsort p.g R) (p.vc.valAt iv (19 * j + 18 + 1)) := by
  intro r w s hr hw hs
  have hwX : w < p.X := lt_of_lt_of_le hw hp.P_le
  have hG := p.div_g_lt hp r hr
  have ha := Nat.mod_lt r p.g_pos
  rw [p.val_gate, show 19 * j + 18 + 1 = 19 * j + 19 by ring, p.kpos_eq,
    p.gate_comp j 19 0 _ _ _ _ (by norm_num) (by norm_num) hj (by norm_num) ha p.g_pos hwX
      (by decide) (by simp [validB, hw])]
  simp only [evalG, compGate, xorG, show (19 : ℕ) ≠ 1 by norm_num, if_false]
  rw [Finset.sum_congr rfl (fun k hk => p.src_vec hp R 26 _ (hH 26 (by decide) (by decide)) rfl
    (r / p.g) k (r % p.g) w hG (Finset.mem_range.1 hk) ha (by simp [validB, hw]) s hs),
    ← cnt_eq_sum, xor_tbl]
  show Cmp.bxs p.g (fun k => decide (srank p.g (fun c => R (r / p.g * p.g + c)) k = r % p.g) &&
    (R (r / p.g * p.g + k)).testBit (w * p.W + s)) = _
  rw [bxs_srank _ _ _ _ ha]
  rfl
theorem comp_all (hp : p.Ok) (iv : ℕ → ℕ → Bool) (R : ℕ → ℕ) (hR : ∀ r, R r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (kd t : ℕ) (h : stg kd = t + 1) (ht1 : 1 ≤ t) (ht : t ≤ 17)
    (hH : p.Hold R t (p.vc.valAt iv (19 * j + t))) :
    p.KH R kd (p.vc.valAt iv (19 * j + t + 1)) := by
  have hkd := Prm.stg_lt kd (by omega)
  interval_cases kd <;> simp only [stg] at h <;> (try omega)
  · obtain rfl : t = 1 := by omega
    exact p.c2 hp iv R hR j hj hH
  · obtain rfl : t = 2 := by omega
    exact p.c3 hp iv R hR j hj hH
  · obtain rfl : t = 3 := by omega
    exact p.c4 hp iv R hR j hj hH
  · obtain rfl : t = 3 := by omega
    exact p.c5 hp iv R hR j hj hH
  · obtain rfl : t = 4 := by omega
    exact p.c6 hp iv R hR j hj hH
  · obtain rfl : t = 5 := by omega
    exact p.c7 hp iv R hR j hj hH
  · obtain rfl : t = 5 := by omega
    exact p.c8 hp iv R hR j hj hH
  · obtain rfl : t = 5 := by omega
    exact p.c9 hp iv R hR j hj hH
  · obtain rfl : t = 6 := by omega
    exact p.c10 hp iv R hR j hj hH
  · obtain rfl : t = 6 := by omega
    exact p.c11 hp iv R hR j hj hH
  · obtain rfl : t = 6 := by omega
    exact p.c12 hp iv R hR j hj hH
  · obtain rfl : t = 7 := by omega
    exact p.c13 hp iv R hR j hj hH
  · obtain rfl : t = 8 := by omega
    exact p.c14 hp iv R hR j hj hH
  · obtain rfl : t = 9 := by omega
    exact p.c15 hp iv R hR j hj hH
  · obtain rfl : t = 9 := by omega
    exact p.c16 hp iv R hR j hj hH
  · obtain rfl : t = 10 := by omega
    exact p.c17 hp iv R hR j hj hH
  · obtain rfl : t = 10 := by omega
    exact p.c18 hp iv R hR j hj hH
  · obtain rfl : t = 11 := by omega
    exact p.c19 hp iv R hR j hj hH
  · obtain rfl : t = 11 := by omega
    exact p.c20 hp iv R hR j hj hH
  · obtain rfl : t = 12 := by omega
    exact p.c21 hp iv R hR j hj hH
  · obtain rfl : t = 13 := by omega
    exact p.c22 hp iv R hR j hj hH
  · obtain rfl : t = 14 := by omega
    exact p.c23 hp iv R hR j hj hH
  · obtain rfl : t = 15 := by omega
    exact p.c24 hp iv R hR j hj hH
  · obtain rfl : t = 16 := by omega
    exact p.c25 hp iv R hR j hj hH
  · obtain rfl : t = 17 := by omega
    exact p.c26 hp iv R hR j hj hH
theorem hold_all (hp : p.Ok) (iv : ℕ → ℕ → Bool) (Y : ℕ → ℕ) (hY : ∀ r, Y r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold0 Y (p.vc.valAt iv (19 * j))) :
    ∀ t, 1 ≤ t → t ≤ 18 →
      p.Hold (fun r => Y (Net.wire p.c0 p.K j r)) t (p.vc.valAt iv (19 * j + t)) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h1 h2
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; exact p.hold_st1 hp iv Y j hj hH
    · exact p.hold_step hp iv _ j t hj h0 h2 (ih h0 (by omega))
        (fun kd hk => p.comp_all hp iv _ (fun r => hY _) j hj kd t hk h0 (by omega) (ih h0 (by omega)))
theorem hold_round (hp : p.Ok) (iv : ℕ → ℕ → Bool) (Y : ℕ → ℕ) (hY : ∀ r, Y r < 2 ^ (p.P * p.W))
    (j : ℕ) (hj : j < 4 ^ p.K) (hH : p.Hold0 Y (p.vc.valAt iv (19 * j))) :
    p.Hold0 (Net.gsort p.g (fun r => Y (Net.wire p.c0 p.K j r))) (p.vc.valAt iv (19 * (j + 1))) := by
  have := p.hold_st19 hp iv _ j hj (p.hold_all hp iv Y hY j hj hH 18 (by norm_num) le_rfl)
  rwa [show 19 * j + 18 + 1 = 19 * (j + 1) by ring] at this
theorem gsort_lt (g : ℕ) (Y : ℕ → ℕ) (B : ℕ) (hB : 0 < B) (hY : ∀ r, Y r < B) (r : ℕ) :
    Net.gsort g Y r < B := by
  unfold Net.gsort
  rw [List.getD_eq_getElem?_getD]
  cases h : ((List.ofFn (fun j : Fin g => Y (r / g * g + j))).insertionSort (· ≤ ·))[r % g]? with
  | none => simpa using hB
  | some v =>
    simp only [Option.getD_some]
    have hm := List.mem_of_getElem? h
    have hm2 := (List.perm_insertionSort _ _).subset hm
    rw [List.mem_ofFn] at hm2
    obtain ⟨i, rfl⟩ := hm2
    exact hY _
theorem runNet_lt (f : ℕ → ℕ) (B : ℕ) (hB : 0 < B) (hf : ∀ r, f r < B) (j r : ℕ) :
    Net.runNet p.c0 p.K f j r < B := by
  induction j generalizing r with
  | zero => exact gsort_lt _ _ _ hB (fun r => hf _) r
  | succ j ih => exact gsort_lt _ _ _ hB (fun r => ih _) r
theorem hold_net (hp : p.Ok) (iv : ℕ → ℕ → Bool) (f : ℕ → ℕ) (hf : ∀ r, f r < 2 ^ (p.P * p.W))
    (hH : p.Hold0 f (p.vc.valAt iv 0)) :
    ∀ j, j < 4 ^ p.K → p.Hold0 (Net.runNet p.c0 p.K f j) (p.vc.valAt iv (19 * (j + 1))) := by
  intro j
  induction j with
  | zero =>
    intro hj
    exact p.hold_round hp iv f hf 0 hj (by simpa using hH)
  | succ j ih =>
    intro hj
    exact p.hold_round hp iv _ (p.runNet_lt f _ (Nat.pow_pos (by norm_num)) hf j) (j + 1) hj
      (ih (by omega))
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace CS494S.Sort
open CatalyticSorting494.Sorting
theorem sum_range_mul' (u v : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (u * v), f i = ∑ q ∈ Finset.range u, ∑ r ∈ Finset.range v, f (q * v + r) := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
theorem sum_lt_ind (X M c : ℕ) (hM : M ≤ X) :
    ∑ x ∈ Finset.range X, (if x < M then c else 0) = M * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (Finset.range X).filter (fun x => x < M) = Finset.range M := by
    ext x; simp; omega
  rw [this, Finset.card_range]
namespace Prm
variable (p : Prm)
theorem compGate_fan (j t kd G a b x : ℕ) (ha : a < p.g) (hv : p.validB kd b x = true) :
    (p.compGate j t kd G a b x).fanin ≤ 2 + p.bigF kd := by
  have hkd := p.validB_lt kd b x hv
  interval_cases kd <;> simp only [compGate, bigF, copyG, xorG, norG, orG, orSumG, andG, laneG,
    exactG] <;> (try split_ifs) <;> (try simp only [copyG, xorG]) <;> omega
def hw (i : ℕ) : ℕ := if p.validB (p.kOf i) (p.bOf i) (p.xOf i) = true then p.bigF (p.kOf i) else 0
theorem fanin_le (ℓ i : ℕ) : (p.gate ℓ i).fanin ≤ 2 + p.hw i := by
  unfold gate
  split_ifs with h1 h2 h3 h4
  · show 1 ≤ _; omega
  · rw [Bool.and_eq_true] at h3
    unfold hw; rw [if_pos h3.2]
    exact p.compGate_fan _ _ _ _ _ _ _ (p.aOf_lt i) h3.2
  · show 1 ≤ _; omega
  · show 1 ≤ _; omega
  · show 1 ≤ _; omega
theorem node_work (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) :
    (1 + p.vc.fanin ℓ i + if p.vc.vec ℓ i then p.vc.md ℓ i else 0) ≤ 7 + p.hw i := by
  obtain ⟨-, -, hv, -⟩ := p.node_ok hp ℓ i hℓ hi
  have hf := p.fanin_le ℓ i
  show 1 + (p.gate ℓ i).fanin + (if isVec (p.kOf i) then (p.gate ℓ i).md else 0) ≤ _
  split_ifs with h
  · have := hv h; omega
  · omega
theorem kd_sum (hp : p.Ok) (kd : ℕ) (hkd : kd < 32) :
    ∑ a ∈ Finset.range p.g, ∑ b ∈ Finset.range p.g, ∑ x ∈ Finset.range p.X,
      (if p.validB kd b x = true then p.bigF kd else 0) ≤
      p.g * p.g * (p.Q * p.Q + p.W * p.W + 2 * p.g) := by
  have hQX : p.Q ≤ p.X := le_trans p.Q_le_P hp.P_le
  have hPX := hp.P_le
  have hWX := hp.W_le
  have hX := p.X_pos
  have h1 := Nat.zero_le (p.g * p.g * (p.W * p.W))
  have h2 := Nat.zero_le (p.g * p.g * p.g)
  have h3 := Nat.zero_le (p.g * p.g * (p.Q * p.Q))
  have h4 : p.Q ≤ p.Q * p.Q := Nat.le_mul_of_pos_left _ p.Q_pos
  have h5 : p.W ≤ p.W * p.W := Nat.le_mul_of_pos_left _ (by have := hp.W_ge; omega)
  interval_cases kd <;>
    simp only [validB, bigF, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, Bool.false_eq_true,
      if_false, Finset.sum_const_zero, Nat.zero_le, ite_self, mul_zero]
  · 
    have : ∀ b, ∑ x ∈ Finset.range p.X, (if b = 0 ∧ x < p.P then p.g else 0) =
        if b = 0 then p.P * p.g else 0 := by
      intro b
      by_cases hb : b = 0
      · simp only [hb, true_and, if_true]; exact sum_lt_ind _ _ _ hPX
      · simp [hb]
    simp only [this, Finset.sum_ite_eq', Finset.mem_range, p.g_pos, if_true, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    unfold P; nlinarith
  all_goals
    first
    | (simp only [sum_lt_ind _ _ _ hQX, sum_lt_ind _ _ _ hWX, Finset.sum_const, Finset.card_range,
        smul_eq_mul]; nlinarith)
    | (simp only [Finset.sum_ite_eq', Finset.mem_range, hX, if_true, Finset.sum_const,
        Finset.card_range, smul_eq_mul]; nlinarith)
theorem levelWork_le (hp : p.Ok) (ℓ : ℕ) (hℓ : ℓ ≤ p.depth) : levelWork p.vc ℓ ≤ p.E := by
  unfold levelWork
  have hsz : p.vc.size ℓ = p.NGr * 32 * p.g * p.g * p.X := by
    show p.sz = _; unfold sz; ring
  calc _ ≤ ∑ i ∈ Finset.range (p.vc.size ℓ), (7 + p.hw i) := by
        apply Finset.sum_le_sum; intro i hi
        exact p.node_work hp ℓ i hℓ (Finset.mem_range.1 hi)
    _ = 7 * p.sz + ∑ i ∈ Finset.range (p.vc.size ℓ), p.hw i := by
        rw [Finset.sum_add_distrib]; simp [vc]; ring
    _ ≤ 7 * p.sz + p.NGr * 32 * (p.g * p.g * (p.Q * p.Q + p.W * p.W + 2 * p.g)) := by
        apply Nat.add_le_add_left
        rw [hsz, sum_range_mul', sum_range_mul', sum_range_mul', sum_range_mul']
        calc _ ≤ ∑ G ∈ Finset.range p.NGr, ∑ kd ∈ Finset.range 32,
              p.g * p.g * (p.Q * p.Q + p.W * p.W + 2 * p.g) := by
              apply Finset.sum_le_sum; intro G hG
              apply Finset.sum_le_sum; intro kd hkd
              have hkd' := Finset.mem_range.1 hkd
              calc _ = ∑ a ∈ Finset.range p.g, ∑ b ∈ Finset.range p.g, ∑ x ∈ Finset.range p.X,
                    (if p.validB kd b x = true then p.bigF kd else 0) := by
                    apply Finset.sum_congr rfl; intro a ha
                    apply Finset.sum_congr rfl; intro b hb
                    apply Finset.sum_congr rfl; intro x hx
                    have ha' := Finset.mem_range.1 ha
                    have hb' := Finset.mem_range.1 hb
                    have hx' := Finset.mem_range.1 hx
                    show p.hw (p.enc G kd a b x) = _
                    unfold hw
                    rw [p.kOf_enc _ _ _ _ _ hkd' ha' hb' hx', p.bOf_enc _ _ _ _ _ hb' hx',
                      p.xOf_enc _ _ _ _ _ hx']
                _ ≤ _ := p.kd_sum hp kd hkd'
          _ = _ := by simp [Finset.sum_const, Finset.card_range]; ring
    _ ≤ p.E := by
        unfold E
        have hN : p.N = p.NGr * p.g := p.N_eq hp.c0_le
        rw [hN]
        have := Nat.zero_le (p.NGr * p.g * p.g * p.g)
        have := Nat.zero_le (p.NGr * p.g * p.g * (p.Q * p.Q + p.W * p.W))
        nlinarith
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S.Sort
open CatalyticSorting494.Sorting
def rk (kd : ℕ) : ℕ :=
  match kd with
  | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 13 => 5 | 21 => 6 | 25 => 7 | _ => 0
def rinv (r : ℕ) : ℕ :=
  match r with
  | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 13 | 6 => 21 | _ => 25
theorem rk_cases (kd : ℕ) (h : rk kd ≠ 0) :
    kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 13 ∨ kd = 21 ∨ kd = 25 := by
  unfold rk at h; split at h <;> simp_all
theorem rinv_rk (kd : ℕ) (h : rk kd ≠ 0) : rinv (rk kd) = kd := by
  rcases rk_cases kd h with h | h | h | h | h | h | h <;> subst h <;> rfl
theorem rk_lt (kd : ℕ) : rk kd < 8 := by unfold rk; split <;> omega
namespace Prm
variable (p : Prm)
def NP : ℕ := p.NGr * p.g * p.g
def Xs (r : ℕ) : ℕ :=
  match r with
  | 1 => p.X | 2 | 3 | 4 | 5 => p.Q | 6 => p.MW | _ => 1
def Ms (r : ℕ) : ℕ :=
  match r with
  | 0 => 4 | 1 => p.MW | 2 | 3 | 4 | 5 => 2 * p.Q | 6 => p.MW | _ => 2 * p.g
def cnt (r : ℕ) : ℕ := if r = 0 then p.sz else p.NP * p.Xs r
def rB (r : ℕ) : ℕ := ∑ q ∈ Finset.range r, p.cnt q * p.Ms q
def HPL : ℕ := 4 * p.sz + p.NP * (p.X * p.MW + 8 * (p.Q * p.Q) + p.MW * p.MW + 2 * p.g)
def HP : ℕ := (p.depth + 1) * p.HPL
def isBig (ℓ i : ℕ) : Bool :=
  decide (1 ≤ ℓ) && decide (ℓ ≤ 19 * 4 ^ p.K) && isComp ((ℓ - 1) % 19 + 1) (p.kOf i) &&
    p.validB (p.kOf i) (p.bOf i) (p.xOf i) && rk (p.kOf i) != 0
def rg (ℓ i : ℕ) : ℕ := if p.isBig ℓ i then rk (p.kOf i) else 0
def pidx (i : ℕ) : ℕ := (p.GOf i * p.g + p.aOf i) * p.g + p.bOf i
def slot (ℓ i : ℕ) : ℕ := if p.isBig ℓ i then p.pidx i * p.Xs (rk (p.kOf i)) + p.xOf i else i
def off (ℓ i : ℕ) : ℕ := p.rB (p.rg ℓ i) + p.slot ℓ i * p.Ms (p.rg ℓ i)
def heapPos (ℓ i : ℕ) : ℕ := ℓ * p.HPL + p.off ℓ i
theorem NP_eq (hc : p.c0 ≤ p.lN) : p.NP = p.N * p.g := by
  rw [p.N_eq hc]; rfl
theorem rB8 : p.rB 8 = p.HPL := by
  simp only [rB, HPL, Finset.sum_range_succ, Finset.sum_range_zero, cnt, Xs, Ms]
  simp only [if_pos, if_neg, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, Nat.succ_ne_zero]
  ring
theorem rB_succ (r : ℕ) : p.rB (r + 1) = p.rB r + p.cnt r * p.Ms r := Finset.sum_range_succ _ _
theorem rB_mono {r r' : ℕ} (h : r ≤ r') : p.rB r ≤ p.rB r' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
theorem rg_lt (ℓ i : ℕ) : p.rg ℓ i < 8 := by
  unfold rg; split
  · exact rk_lt _
  · omega
theorem big_iff (ℓ i : ℕ) : p.isBig ℓ i = true ↔ p.rg ℓ i ≠ 0 := by
  unfold rg; constructor
  · intro h; rw [if_pos h]; unfold isBig at h; simp at h; exact h.2
  · intro h; by_contra h'; rw [if_neg h'] at h; exact h rfl
theorem big_x (hp : p.Ok) (ℓ i : ℕ) (h : p.isBig ℓ i = true) : p.xOf i < p.Xs (rk (p.kOf i)) := by
  unfold isBig at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hv⟩, hr⟩ := h
  have hPX := hp.P_le
  have hQ := p.Q_pos
  have hQP := p.Q_le_P
  have hW : p.W < p.MW := Nat.lt_pow_succ_log_self (by norm_num) _
  rcases rk_cases _ hr with h | h | h | h | h | h | h <;> rw [h] at hv ⊢ <;>
    simp [validB] at hv <;> simp [rk, Xs] <;> omega
theorem pidx_lt (i : ℕ) (hi : i < p.sz) : p.pidx i < p.NP := by
  unfold pidx NP
  have h1 := lt_mul_succ (p.GOf i) p.g _ (p.aOf_lt i)
  have h2 := lt_mul_succ (p.GOf i * p.g + p.aOf i) p.g _ (p.bOf_lt i)
  have h3 : p.GOf i * p.g + p.aOf i + 1 ≤ p.NGr * p.g :=
    le_trans (Nat.succ_le_of_lt h1) (Nat.mul_le_mul_right _ (p.GOf_lt i hi))
  calc _ < _ := h2
    _ ≤ _ := Nat.mul_le_mul_right _ h3
theorem compGate_md_small (j t kd G a b x : ℕ) (h : rk kd = 0) :
    (p.compGate j t kd G a b x).md ≤ 4 := by
  unfold compGate
  split <;> (try split_ifs) <;> simp_all [rk, copyG, xorG, andG, laneG]
theorem compGate_md_big (j t kd G a b x : ℕ) (h : rk kd ≠ 0) :
    (p.compGate j t kd G a b x).md = p.Ms (rk kd) := by
  rcases rk_cases kd h with h | h | h | h | h | h | h <;> subst h <;> rfl
theorem md_heap (ℓ i : ℕ) (h1 : 1 ≤ ℓ) : p.vc.md ℓ i ≤ p.Ms (p.rg ℓ i) := by
  show (p.gate ℓ i).md ≤ _
  by_cases hb : p.isBig ℓ i = true
  · have hb' := hb
    unfold isBig at hb'
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hb'
    obtain ⟨⟨⟨⟨-, h2⟩, hc⟩, hv⟩, hr⟩ := hb'
    unfold gate
    rw [if_neg (by omega), if_pos h2, if_pos (by rw [hc, hv]; rfl), p.compGate_md_big _ _ _ _ _ _ _ hr]
    unfold rg; rw [if_pos hb]
  · have hr : p.rg ℓ i = 0 := by unfold rg; rw [if_neg hb]
    rw [hr]
    show _ ≤ 4
    unfold gate
    rw [if_neg (by omega)]
    split_ifs with h2 hc
    · rw [Bool.and_eq_true] at hc
      apply p.compGate_md_small
      by_contra hne
      apply hb
      unfold isBig
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      exact ⟨⟨⟨⟨h1, h2⟩, hc.1⟩, hc.2⟩, hne⟩
    all_goals simp [copyG]
theorem slot_lt (hp : p.Ok) (ℓ i : ℕ) (hi : i < p.sz) : p.slot ℓ i < p.cnt (p.rg ℓ i) := by
  unfold slot cnt
  by_cases hb : p.isBig ℓ i = true
  · have hr := (p.big_iff ℓ i).1 hb
    rw [if_pos hb, if_neg hr]
    unfold rg; rw [if_pos hb]
    have hx := p.big_x hp ℓ i hb
    calc _ < (p.pidx i + 1) * p.Xs (rk (p.kOf i)) := lt_mul_succ _ _ _ hx
      _ ≤ _ := Nat.mul_le_mul_right _ (p.pidx_lt i hi)
  · have hr : p.rg ℓ i = 0 := by unfold rg; rw [if_neg hb]
    rw [if_neg hb, hr, if_pos rfl]; exact hi
theorem off_lt (hp : p.Ok) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hi : i < p.sz) (hv : v < p.vc.md ℓ i) :
    p.off ℓ i + v < p.rB (p.rg ℓ i + 1) := by
  have hm := p.md_heap ℓ i h1
  have hs := p.slot_lt hp ℓ i hi
  rw [rB_succ]
  unfold off
  have : (p.slot ℓ i + 1) * p.Ms (p.rg ℓ i) ≤ p.cnt (p.rg ℓ i) * p.Ms (p.rg ℓ i) :=
    Nat.mul_le_mul_right _ hs
  rw [add_mul, one_mul] at this
  omega
theorem off_lt_HPL (hp : p.Ok) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hi : i < p.sz) (hv : v < p.vc.md ℓ i) :
    p.off ℓ i + v < p.HPL := by
  have := p.off_lt hp ℓ i v h1 hi hv
  have := p.rB_mono (show p.rg ℓ i + 1 ≤ 8 from p.rg_lt ℓ i)
  rw [rB8] at this; omega
theorem heap_le (hp : p.Ok) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) :
    p.heapPos ℓ i + p.vc.md ℓ i ≤ p.HP := by
  have hm : 0 < p.vc.md ℓ i := ((p.node_ok hp ℓ i hℓ hi).1).1
  have h := p.off_lt_HPL hp ℓ i (p.vc.md ℓ i - 1) h1 hi (by omega)
  have h2 : (ℓ + 1) * p.HPL ≤ (p.depth + 1) * p.HPL := Nat.mul_le_mul_right _ (by omega)
  unfold heapPos HP
  rw [add_mul, one_mul] at h2
  omega
theorem heap_disj (hp : p.Ok) (ℓ i ℓ' i' v v' : ℕ) (h1 : 1 ≤ ℓ) (hi : i < p.sz) (h1' : 1 ≤ ℓ')
    (hi' : i' < p.sz) (hv : v < p.vc.md ℓ i) (hv' : v' < p.vc.md ℓ' i')
    (he : p.heapPos ℓ i + v = p.heapPos ℓ' i' + v') : ℓ = ℓ' ∧ i = i' := by
  unfold heapPos at he
  rw [Nat.add_assoc, Nat.add_assoc] at he
  have d1 := dm ℓ p.HPL _ (p.off_lt_HPL hp ℓ i v h1 hi hv)
  have d2 := dm ℓ' p.HPL _ (p.off_lt_HPL hp ℓ' i' v' h1' hi' hv')
  rw [he] at d1
  have hl : ℓ = ℓ' := d1.1.symm.trans d2.1
  subst hl
  refine ⟨rfl, ?_⟩
  have ho : p.off ℓ i + v = p.off ℓ i' + v' := d1.2.symm.trans d2.2
  have l1 := p.off_lt hp ℓ i v h1 hi hv
  have l2 := p.off_lt hp ℓ i' v' h1' hi' hv'
  have hm := p.md_heap ℓ i h1
  have hm' := p.md_heap ℓ i' h1'
  rcases lt_trichotomy (p.rg ℓ i) (p.rg ℓ i') with hr | hr | hr
  · have := p.rB_mono (show p.rg ℓ i + 1 ≤ p.rg ℓ i' from hr)
    unfold off at ho l1 l2; omega
  swap
  · have := p.rB_mono (show p.rg ℓ i' + 1 ≤ p.rg ℓ i from hr)
    unfold off at ho l1 l2; omega
  unfold off at ho
  rw [hr] at ho hm
  have hs : p.slot ℓ i * p.Ms (p.rg ℓ i') + v = p.slot ℓ i' * p.Ms (p.rg ℓ i') + v' := by omega
  have e1 := dm (p.slot ℓ i) (p.Ms (p.rg ℓ i')) v (by omega)
  have e2 := dm (p.slot ℓ i') (p.Ms (p.rg ℓ i')) v' (by omega)
  rw [hs] at e1
  have hsl : p.slot ℓ i = p.slot ℓ i' := e1.1.symm.trans e2.1
  by_cases hb : p.isBig ℓ i = true
  · have hb' : p.isBig ℓ i' = true := by
      rw [p.big_iff] at hb ⊢; rw [← hr]; exact hb
    have hk : p.kOf i = p.kOf i' := by
      have h3 : rk (p.kOf i) = rk (p.kOf i') := by
        have := hr; unfold rg at this; rwa [if_pos hb, if_pos hb'] at this
      have h4 : rk (p.kOf i) ≠ 0 := by
        have := (p.big_iff ℓ i).1 hb; unfold rg at this; rwa [if_pos hb] at this
      calc p.kOf i = rinv (rk (p.kOf i)) := (rinv_rk _ h4).symm
        _ = rinv (rk (p.kOf i')) := by rw [h3]
        _ = p.kOf i' := rinv_rk _ (h3 ▸ h4)
    unfold slot at hsl
    rw [if_pos hb, if_pos hb', hk] at hsl
    have x1 := dm (p.pidx i) _ _ (hk ▸ p.big_x hp ℓ i hb)
    have x2 := dm (p.pidx i') _ _ (p.big_x hp ℓ i' hb')
    rw [hsl] at x1
    have hpi : p.pidx i = p.pidx i' := x1.1.symm.trans x2.1
    have hx : p.xOf i = p.xOf i' := x1.2.symm.trans x2.2
    unfold pidx at hpi
    have b1 := dm (p.GOf i * p.g + p.aOf i) _ _ (p.bOf_lt i)
    have b2 := dm (p.GOf i' * p.g + p.aOf i') _ _ (p.bOf_lt i')
    rw [hpi] at b1
    have a1 := dm (p.GOf i) _ _ (p.aOf_lt i)
    have a2 := dm (p.GOf i') _ _ (p.aOf_lt i')
    rw [b1.1.symm.trans b2.1] at a1
    rw [← p.enc_dec i, ← p.enc_dec i', a1.1.symm.trans a2.1, a1.2.symm.trans a2.2,
      b1.2.symm.trans b2.2, hk, hx]
  · have hb' : ¬ p.isBig ℓ i' = true := by
      rw [p.big_iff] at hb ⊢; rw [← hr]; exact hb
    unfold slot at hsl
    rwa [if_neg hb, if_neg hb'] at hsl
theorem gate_sel (ℓ i : ℕ) :
    (∀ k, (p.gate ℓ i).sel k = .al) ∨ (p.gate ℓ i).md = 2 ∨ (p.gate ℓ i).md = p.MW := by
  unfold gate
  split_ifs
  all_goals first
    | (left; intro k; rfl)
    | (unfold compGate; split <;> (try split_ifs) <;>
        simp [copyG, xorG, norG, orG, orSumG, andG, laneG, exactG])
theorem kap_ge : 2 ≤ p.kap ∧ Nat.log 2 p.W + 1 ≤ p.kap := by unfold kap; omega
theorem md_dvdW (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) :
    p.vc.md ℓ i ∣ 2 ^ p.W := by
  obtain ⟨e, he, h⟩ := p.md_pow hp ℓ i hℓ hi
  rw [h]; exact Nat.pow_dvd_pow 2 (le_trans he hp.eMax_le)
theorem md_dvdV (hp : p.Ok) (ℓ i k : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz)
    (hk : k < p.vc.fanin ℓ i) (hvs : p.vc.vec (ℓ - 1) (p.vc.src ℓ i k) = true) :
    p.vc.md ℓ i ∣ 2 ^ p.kap := by
  have hK := p.kap_ge
  obtain ⟨⟨-, -, hok⟩, -, hv4, e, -, he⟩ := p.node_ok hp ℓ i hℓ hi
  by_cases hvec : isVec (p.kOf i) = true
  · have h4 := hv4 hvec
    change (p.gate ℓ i).md ∣ _
    rw [he] at h4 ⊢
    have : e ≤ 2 := by
      by_contra hc
      have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.pow_dvd_pow 2 (by omega)
  · have hs := (hok k hk).2
    change isVec (p.kOf ((p.gate ℓ i).src k)) = true at hvs
    have hna : (p.gate ℓ i).sel k ≠ .al := by
      intro hal; rw [hal] at hs; exact hvec (hs hvs)
    change (p.gate ℓ i).md ∣ _
    rcases p.gate_sel ℓ i with h | h | h
    · exact absurd (h k) hna
    · rw [h]; exact dvd_trans (by norm_num : 2 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hK.1)
    · rw [h]; exact Nat.pow_dvd_pow 2 hK.2
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace CS494S.Sort
open CatalyticSorting494.Sorting CS494S.Cmp
namespace Prm
variable (p : Prm)
theorem ext_lt (hp : p.Ok) (keys : List ℕ) (hk : IsKeyList p.n p.b keys) (r : ℕ) :
    p.ext keys r < 2 ^ (p.P * p.W) := by
  have h1 : p.ext keys r < 2 ^ (p.b + 1) := by
    unfold ext
    split_ifs with h
    · have hr : r < keys.length := by rw [hk.1]; exact h
      rw [List.getD_eq_getElem _ _ hr]
      exact lt_trans (hk.2 _ (List.getElem_mem hr)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hp.bits)
theorem hold_in (hp : p.Ok) (keys : List ℕ) :
    p.Hold0 (p.ext keys) (p.vc.valAt (p.iv keys) 0) := by
  intro r w s hr hw hs
  have hwX : w < p.X := lt_of_lt_of_le hw hp.P_le
  obtain ⟨h1, h2, h3, h4, h5⟩ := p.kpos_dec hp r w hwX
  show p.iv keys (p.kpos r w) s = _
  unfold iv pos
  rw [h1, h2, h3, h4, h5, Nat.div_add_mod']
  simp [hw]
theorem depth_pos : 1 ≤ 4 ^ p.K := Nat.one_le_pow _ _ (by norm_num)
theorem val_final (hp : p.Ok) (keys : List ℕ) (hk : IsKeyList p.n p.b keys) (G a x s : ℕ)
    (hG : G < p.NGr) (ha : a < p.g) (hx : x < p.P) (hs : s < p.W) :
    p.vc.valAt (p.iv keys) p.depth (p.enc G 0 a 0 x) s =
      (((List.ofFn (fun i : Fin p.N => p.ext keys i)).insertionSort (· ≤ ·)).getD (G * p.g + a) 0).testBit
        (x * p.W + s) := by
  have e : p.vc.valAt (p.iv keys) p.depth (p.enc G 0 a 0 x) s =
      p.evalG (p.vc.valAt (p.iv keys) (19 * 4 ^ p.K)) (p.gate p.depth (p.enc G 0 a 0 x)) s := rfl
  have hxX : x < p.X := lt_of_lt_of_le hx hp.P_le
  have hpos := p.pos_lt G a hp.c0_le hG ha
  have hf := Net.fout_lt p.c0 p.K _ hp.c0_ge hpos
  rw [e, p.gate_route G a x ha hx hp.P_le, p.evalG_copy, (p.kpos_dec hp _ x hxX).1]
  simp only [isVec, beq_self_eq_true, Bool.true_or, if_true]
  have hn := p.hold_net hp (p.iv keys) (p.ext keys) (p.ext_lt hp keys hk) (p.hold_in hp keys)
    (4 ^ p.K - 1) (by have := p.depth_pos; omega)
  rw [show 4 ^ p.K - 1 + 1 = 4 ^ p.K by have := p.depth_pos; omega] at hn
  rw [hn _ x s hf hx hs]
  have := Net.netOut_eq p.c0 p.K hp.c0_ge (p.ext keys) (G * p.g + a) hpos
  unfold Net.netOut at this
  rw [this]
  rfl
theorem sortedOutput_length (keys : List ℕ) (hk : IsKeyList p.n p.b keys) :
    (sortedOutput p.b keys).length = p.n * p.b := by
  unfold sortedOutput
  rw [flatMap_natBits_length, List.length_insertionSort, hk.1]
theorem act_iff (i : ℕ) : p.om.act i = true ↔
    p.kOf i = 0 ∧ p.bOf i = 0 ∧ p.xOf i < p.P ∧ p.pos i < p.n ∧ p.xOf i * p.W < p.b := by
  simp [om, and_assoc]
theorem act_enc (hp : p.Ok) (i : ℕ) (h : p.om.act i = true) :
    i = p.enc (p.GOf i) 0 (p.aOf i) 0 (p.xOf i) := by
  rw [act_iff] at h
  have := p.enc_dec i
  rw [h.1, h.2.1] at this
  exact this.symm
theorem pos_enc (hp : p.Ok) (G a x : ℕ) (ha : a < p.g) (hx : x < p.X) :
    p.pos (p.enc G 0 a 0 x) = G * p.g + a := by
  unfold pos
  rw [p.GOf_enc _ _ _ _ _ (by norm_num) ha p.g_pos hx, p.aOf_enc _ _ _ _ _ ha p.g_pos hx]
theorem pure (hp : p.Ok) (keys : List ℕ) (hk : IsKeyList p.n p.b keys) (base : ℕ)
    (hbase : p.n * p.b ≤ base) :
    PureHyp p.W p.vc (p.iv keys) p.om (sortedOutput p.b keys) p.heapPos p.LS p.HP p.kap base := by
  have hyl := p.sortedOutput_length keys hk
  have hW : 0 < p.W := by have := hp.W_ge; omega
  have hkap : p.kap ≤ p.W := le_trans (by unfold kap eMax; omega) hp.eMax_le
  refine ⟨rfl, p.wf hp, fun ℓ _ => le_of_eq (p.sz_eq hp.c0_le),
    fun ℓ i h1 h2 hi _ => p.heap_le hp ℓ i h1 h2 hi,
    fun ℓ i ℓ' i' v v' h1 _ hi _ h1' _ hi' _ hv hv' he => p.heap_disj hp ℓ i ℓ' i' v v' h1 hi h1' hi' hv hv' he,
    fun ℓ i _ h2 hi => p.md_dvdW hp ℓ i h2 hi,
    fun ℓ i k _ h2 hi hk hv => p.md_dvdV hp ℓ i k h2 hi hk hv,
    ⟨by have := p.kap_ge; omega, hkap⟩,
    fun ℓ i _ h2 hi hv => (p.node_ok hp ℓ i h2 hi).2.2.1 hv, ?_, ?_, ?_, ?_, by rw [hyl]; exact hbase⟩
  · 
    intro i hi hact
    have h := (p.act_iff i).1 hact
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · show min p.W (p.b - p.xOf i * p.W) ≤ (if isVec (p.kOf i) then p.W else 1)
      rw [h.1]; simp [isVec]
    · show p.pos i * p.b + p.xOf i * p.W + (min p.W (p.b - p.xOf i * p.W) - 0) ≤ _
      rw [hyl]
      have : (p.pos i + 1) * p.b ≤ p.n * p.b := Nat.mul_le_mul_right _ h.2.2.2.1
      have : (p.pos i + 1) * p.b = p.pos i * p.b + p.b := by ring
      have := min_le_right p.W (p.b - p.xOf i * p.W)
      omega
  · 
    intro i s hi hact hlo hhi
    have h := (p.act_iff i).1 hact
    have hs : s < p.W := lt_of_lt_of_le hhi (min_le_left _ _)
    have hsb : p.xOf i * p.W + s < p.b := by
      have := lt_of_lt_of_le hhi (min_le_right _ _); omega
    show (sortedOutput p.b keys).getD (p.pos i * p.b + p.xOf i * p.W + (s - 0)) false = _
    rw [Nat.sub_zero, Nat.add_assoc]
    unfold sortedOutput
    rw [flatMap_natBits_getD _ _ _ _ (by rw [List.length_insertionSort, hk.1]; exact h.2.2.2.1) hsb]
    change _ = p.vc.valAt (p.iv keys) p.depth i s
    conv_rhs => rw [p.act_enc hp i hact]
    rw [p.val_final hp keys hk _ _ _ _ (p.GOf_lt i hi) (p.aOf_lt i) h.2.2.1 hs]
    have hpn : p.GOf i * p.g + p.aOf i < p.n := h.2.2.2.1
    have := sorted_pad p.n p.N p.b keys hk.1 hk.2 hp.n_le _ hpn
    unfold ext
    rw [this]
    rfl
  · 
    intro o ho
    rw [hyl] at ho
    have hb : 0 < p.b := by
      rcases Nat.eq_zero_or_pos p.b with h | h
      · rw [h] at ho; simp at ho
      · exact h
    set q := o / p.b
    set t := o % p.b
    have hq : q < p.n := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact ho
    have ht : t < p.b := Nat.mod_lt _ hb
    have hqN : q < p.N := lt_of_lt_of_le hq hp.n_le
    have hw : t / p.W < p.P := by
      apply Nat.div_lt_of_lt_mul; have := hp.bits; rw [Nat.mul_comm]; omega
    have hwX : t / p.W < p.X := lt_of_lt_of_le hw hp.P_le
    have hG := p.div_g_lt hp q hqN
    have hqa := Nat.mod_lt q p.g_pos
    refine ⟨p.enc (q / p.g) 0 (q % p.g) 0 (t / p.W), t % p.W,
      p.enc_lt _ _ _ _ _ hG (by norm_num) hqa p.g_pos hwX, ?_, Nat.zero_le _, ?_, ?_⟩
    · rw [act_iff, p.kOf_enc _ _ _ _ _ (by norm_num) hqa p.g_pos hwX,
        p.bOf_enc _ _ _ _ _ p.g_pos hwX, p.xOf_enc _ _ _ _ _ hwX, p.pos_enc hp _ _ _ hqa hwX,
        Nat.div_add_mod']
      refine ⟨rfl, rfl, hw, hq, ?_⟩
      have := Nat.div_mul_le_self t p.W; omega
    · show t % p.W < min p.W (p.b - p.xOf (p.enc (q / p.g) 0 (q % p.g) 0 (t / p.W)) * p.W)
      rw [p.xOf_enc _ _ _ _ _ hwX]
      have := Nat.div_add_mod t p.W
      have := Nat.mod_lt t hW
      rw [lt_min_iff]; constructor
      · exact Nat.mod_lt _ hW
      · have : t / p.W * p.W = p.W * (t / p.W) := Nat.mul_comm _ _
        omega
    · show p.pos _ * p.b + p.xOf _ * p.W + (t % p.W - 0) = o
      rw [p.pos_enc hp _ _ _ hqa hwX, Nat.div_add_mod', p.xOf_enc _ _ _ _ _ hwX, Nat.sub_zero,
        Nat.add_assoc, Nat.div_add_mod' t p.W]
      exact Nat.div_add_mod' o p.b
  · 
    intro i s i' s' hi hact hlo hhi hi' hact' hlo' hhi' heq
    have h := (p.act_iff i).1 hact
    have h' := (p.act_iff i').1 hact'
    have hs : s < p.W := lt_of_lt_of_le hhi (min_le_left _ _)
    have hs' : s' < p.W := lt_of_lt_of_le hhi' (min_le_left _ _)
    have hsb : p.xOf i * p.W + s < p.b := by
      have := lt_of_lt_of_le hhi (min_le_right _ _); omega
    have hsb' : p.xOf i' * p.W + s' < p.b := by
      have := lt_of_lt_of_le hhi' (min_le_right _ _); omega
    change p.pos i * p.b + p.xOf i * p.W + (s - 0) = p.pos i' * p.b + p.xOf i' * p.W + (s' - 0) at heq
    rw [Nat.sub_zero, Nat.sub_zero, Nat.add_assoc, Nat.add_assoc] at heq
    have e1 := dm (p.pos i) p.b _ hsb
    have e2 := dm (p.pos i') p.b _ hsb'
    rw [heq] at e1
    have hpp : p.pos i = p.pos i' := e1.1.symm.trans e2.1
    have hxs : p.xOf i * p.W + s = p.xOf i' * p.W + s' := e1.2.symm.trans e2.2
    have f1 := dm (p.xOf i) p.W s hs
    have f2 := dm (p.xOf i') p.W s' hs'
    rw [hxs] at f1
    have hxx : p.xOf i = p.xOf i' := f1.1.symm.trans f2.1
    have hss : s = s' := f1.2.symm.trans f2.2
    refine ⟨?_, hss⟩
    have g1 := dm (p.GOf i) p.g (p.aOf i) (p.aOf_lt i)
    have g2 := dm (p.GOf i') p.g (p.aOf i') (p.aOf_lt i')
    unfold pos at hpp
    rw [hpp] at g1
    rw [p.act_enc hp i hact, p.act_enc hp i' hact', g1.1.symm.trans g2.1, g1.2.symm.trans g2.2, hxx]
end Prm
end CS494S.Sort
end

section
set_option autoImplicit false
namespace CS494S.Sort
def Lof (n b : ℕ) : ℕ := Nat.log 2 (n + b) + 1
def Wof (n b : ℕ) : ℕ := 16 * Lof n b
def Kof (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n) / 4
theorem cs_ge (c k : ℕ) : c ≤ Net.cs c k := by
  induction k with
  | zero => simp [Net.cs]
  | succ k ih => simp only [Net.cs]; omega
theorem c0_exists (n K : ℕ) : ∃ c, 4 ≤ c ∧ Nat.log 2 n < Net.cs c K :=
  ⟨Nat.log 2 n + 4, by omega, lt_of_lt_of_le (by omega) (cs_ge _ _)⟩
def c0of (n : ℕ) : ℕ := Nat.find (c0_exists n (Kof n))
theorem lq_exists (b W : ℕ) (hW : 0 < W) : ∃ q, b + 1 ≤ 2 ^ q * 2 ^ q * W :=
  ⟨b + 1, by
    have h1 : b + 1 < 2 ^ (b + 1) := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
    calc b + 1 ≤ 2 ^ (b + 1) := h1.le
      _ = 2 ^ (b + 1) * 1 * 1 := by ring
      _ ≤ 2 ^ (b + 1) * 2 ^ (b + 1) * W := by gcongr; omega⟩
def lqof (n b : ℕ) : ℕ :=
  Nat.find (lq_exists b (Wof n b) (by unfold Wof Lof; omega))
def lxof (n b : ℕ) : ℕ := max (2 * lqof n b) (Nat.log 2 (Wof n b) + 1)
end CS494S.Sort
end


