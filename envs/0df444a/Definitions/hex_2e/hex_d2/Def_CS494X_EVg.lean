-- Prove2me | Definitions.hex_2e.hex_d2.Def_CS494X_EVg
-- name    : CS494X_EVg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:01.243338+00:00
-- url     : https://prove2.me/theorems/2ed2b510-27db-4e1d-9619-eee92a22902b
-- title:
--   Catalytic sorting machine library, part EVg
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

import Definitions.hex_bd.hex_9e.Def_CS494X_EVb

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
section
variable {x : List Bool} {W S : ℕ}
def RT (x : List Bool) (W S : ℕ) (p : Prog) (st : St) (Q : St → Prop) (c : ℕ) : Prop :=
  ∃ st' c', Run x W S p st st' c' ∧ Q st' ∧ c' ≤ c
theorem RT.mono {p : Prog} {st : St} {Q Q' : St → Prop} {c c' : ℕ} (h : RT x W S p st Q c)
    (hQ : ∀ s, Q s → Q' s) (hc : c ≤ c') : RT x W S p st Q' c' := by
  obtain ⟨s, k, hr, hq, hk⟩ := h
  exact ⟨s, k, hr, hQ s hq, hk.trans hc⟩
theorem RT.seq {p q : Prog} {st : St} {Q1 Q : St → Prop} {c1 c2 : ℕ} (h1 : RT x W S p st Q1 c1)
    (h2 : ∀ s, Q1 s → RT x W S q s Q c2) : RT x W S (.seq p q) st Q (c1 + c2) := by
  obtain ⟨s1, k1, hr1, hq1, hk1⟩ := h1
  obtain ⟨s2, k2, hr2, hq2, hk2⟩ := h2 s1 hq1
  exact ⟨s2, k1 + k2, Run.seq hr1 hr2, hq2, by omega⟩
theorem RT.op {o : Op} {st : St} {Q : St → Prop} (hv : o.Valid S st) (hQ : Q (o.apply x W st)) :
    RT x W S (.op o) st Q (opCost W S) :=
  ⟨_, _, Run.op hv, hQ, le_rfl⟩
theorem RT.iteT {k : Wd} {p q : Prog} {st : St} {Q : St → Prop} {c : ℕ} (hk : st.w k % 2 = 1)
    (h : RT x W S p st Q c) : RT x W S (.ite k p q) st Q (c + ctlCost) := by
  obtain ⟨s, c', hr, hq, hc⟩ := h
  exact ⟨s, c' + ctlCost, Run.iteT hk hr, hq, by omega⟩
theorem RT.iteF {k : Wd} {p q : Prog} {st : St} {Q : St → Prop} {c : ℕ} (hk : st.w k % 2 = 0)
    (h : RT x W S q st Q c) : RT x W S (.ite k p q) st Q (c + ctlCost) := by
  obtain ⟨s, c', hr, hq, hc⟩ := h
  exact ⟨s, c' + ctlCost, Run.iteF hk hr, hq, by omega⟩
theorem RT.loop {k : Wd} {p : Prog} (I : St → Prop) (μ : St → ℕ) (cb : ℕ)
    (hbody : ∀ s, I s → s.w k % 2 = 1 → RT x W S p s (fun s' => I s' ∧ μ s' < μ s) cb) :
    ∀ st, I st → RT x W S (.loop k p) st (fun s => I s ∧ s.w k % 2 = 0)
      ((μ st + 1) * (cb + ctlCost)) := by
  suffices H : ∀ n st, I st → μ st ≤ n → RT x W S (.loop k p) st (fun s => I s ∧ s.w k % 2 = 0)
      ((μ st + 1) * (cb + ctlCost)) from fun st h => H _ st h le_rfl
  intro n
  induction n with
  | zero =>
    intro st hi hμ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by nlinarith⟩
    · obtain ⟨st1, c1, hr, ⟨_, hlt⟩, _⟩ := hbody st hi hb
      omega
  | succ n ih =>
    intro st hi hμ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by nlinarith⟩
    · obtain ⟨st1, c1, hr, ⟨hi1, hlt⟩, hc1⟩ := hbody st hi hb
      obtain ⟨st2, c2, hr2, hp2, hc2⟩ := ih st1 hi1 (by omega)
      refine ⟨st2, c1 + c2 + ctlCost, Run.loopT hb hr hr2, hp2, ?_⟩
      have : (μ st1 + 1) * (cb + ctlCost) ≤ μ st * (cb + ctlCost) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
theorem RT.of_spec {p : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (h : Spec x W S p pre post cost) {st : St} (hp : pre st) :
    RT x W S p st (post st) (cost st) := h st hp
theorem seqs_cons2 (p q : Prog) (r : List Prog) : seqs (p :: q :: r) = .seq p (seqs (q :: r)) :=
  rfl
theorem seqs_one (p : Prog) : seqs [p] = p := rfl
theorem RT.opS {o : Op} {q : Prog} {r : List Prog} {st : St} {Q : St → Prop} {c : ℕ}
    (hv : o.Valid S st) (h : RT x W S (seqs (q :: r)) (o.apply x W st) Q c) :
    RT x W S (seqs (.op o :: q :: r)) st Q (opCost W S + c) :=
  RT.seq (RT.op (Q := fun s => s = o.apply x W st) hv rfl) (fun s hs => hs ▸ h)
theorem RT.prgS {p q : Prog} {r : List Prog} {st : St} {Q1 Q : St → Prop} {c1 c2 : ℕ}
    (h1 : RT x W S p st Q1 c1) (h2 : ∀ s, Q1 s → RT x W S (seqs (q :: r)) s Q c2) :
    RT x W S (seqs (p :: q :: r)) st Q (c1 + c2) := RT.seq h1 h2
theorem RT.opB {o : Op} {q : Prog} {r : List Prog} {st : St} {Q : St → Prop} {c : ℕ}
    (hv : o.Valid S st) (h : RT x W S (seqs (q :: r)) (o.apply x W st) Q (c - opCost W S))
    (hc : opCost W S ≤ c) : RT x W S (seqs (.op o :: q :: r)) st Q c :=
  RT.mono (RT.opS hv h) (fun _ h => h) (by omega)
theorem RT.prgB {p q : Prog} {r : List Prog} {st : St} {Q1 Q : St → Prop} {c1 c : ℕ}
    (h1 : RT x W S p st Q1 c1) (h2 : ∀ s, Q1 s → RT x W S (seqs (q :: r)) s Q (c - c1))
    (hc : c1 ≤ c) : RT x W S (seqs (p :: q :: r)) st Q c :=
  RT.mono (RT.prgS h1 h2) (fun _ h => h) (by omega)
theorem RT.opL {o : Op} {st : St} {Q : St → Prop} {c : ℕ} (hv : o.Valid S st)
    (hQ : Q (o.apply x W st)) (hc : opCost W S ≤ c) : RT x W S (.op o) st Q c :=
  RT.mono (RT.op hv hQ) (fun _ h => h) hc
end
theorem set_w (st : St) (d i : Wd) (v : ℕ) : (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
@[simp] theorem set_ia (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
theorem rdBits_lt' (l : List Bool) (a K : ℕ) : rdBits l a K < 2 ^ K := by
  induction K with
  | zero => simp [rdBits]
  | succ K ih =>
    have h : rdBits l a (K + 1) = rdBits l a K + (l.getD (a + K) false).toNat * 2 ^ K := by
      simp [rdBits, Finset.sum_range_succ]
    rw [h, pow_succ]
    have : (l.getD (a + K) false).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem wrBits_length' (l : List Bool) (a K v : ℕ) : (wrBits l a K v).length = l.length := by
  simp [wrBits]
theorem testBit_lanes (W : ℕ) (f : ℕ → Bool) (s : ℕ) :
    (∑ t ∈ Finset.range W, (f t).toNat * 2 ^ t).testBit s = (decide (s < W) && f s) := by
  induction W with
  | zero => simp
  | succ W ih =>
    have hlt : ∑ t ∈ Finset.range W, (f t).toNat * 2 ^ t < 2 ^ W := by
      clear ih
      induction W with
      | zero => simp
      | succ W ih2 =>
        rw [Finset.sum_range_succ, pow_succ]
        have : (f W).toNat * 2 ^ W ≤ 1 * 2 ^ W := Nat.mul_le_mul_right _ (Bool.toNat_le _)
        omega
    rw [Finset.sum_range_succ, Nat.add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    split_ifs with h
    · rw [ih]; simp [h, show s < W + 1 by omega]
    · rcases Nat.lt_or_ge s (W + 1) with h2 | h2
      · have : s = W := by omega
        subst this
        cases f s <;> simp
      · have h3 : s - W ≠ 0 := by omega
        cases hb : f W <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem lt_of_testBit_ge (n K : ℕ) (h : ∀ j, K ≤ j → n.testBit j = false) : n < 2 ^ K := by
  by_contra hc
  push Not at hc
  have hpos : n ≠ 0 := by
    intro h0; subst h0; simp at hc
  have := Nat.testBit_log2 hpos
  have hk : K ≤ n.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) hc
  rw [h _ hk] at this
  exact absurd this (by simp)
theorem eq_bits (n K : ℕ) (h : n < 2 ^ K) :
    n = ∑ j ∈ Finset.range K, (n.testBit j).toNat * 2 ^ j := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_lanes]
  rcases Nat.lt_or_ge j K with hj | hj
  · simp [hj]
  · simp [show ¬ j < K by omega, Nat.testBit_lt_two_pow (lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by norm_num) hj))]
def rip (a b : ℕ → Bool) (c0 : Bool) : ℕ → Bool
  | 0 => c0
  | j + 1 => (a j && b j) || ((a j ^^ b j) && rip a b c0 j)
theorem rip_sum (a b : ℕ → Bool) (c0 : Bool) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((a j ^^ b j ^^ rip a b c0 j).toNat : ℤ) * 2 ^ j) +
        ((rip a b c0 k).toNat : ℤ) * 2 ^ k =
      (∑ j ∈ Finset.range k, ((a j).toNat : ℤ) * 2 ^ j) +
        (∑ j ∈ Finset.range k, ((b j).toNat : ℤ) * 2 ^ j) + (c0.toNat : ℤ) := by
  induction k with
  | zero => simp [rip]
  | succ k ih =>
    simp only [Finset.sum_range_succ, rip]
    have e : ((a k ^^ b k ^^ rip a b c0 k).toNat : ℤ) +
        2 * (((a k && b k) || ((a k ^^ b k) && rip a b c0 k)).toNat : ℤ) =
        (a k).toNat + (b k).toNat + (rip a b c0 k).toNat := by
      cases a k <;> cases b k <;> cases rip a b c0 k <;> simp
    rw [pow_succ]
    linear_combination ih + (2 : ℤ) ^ k * e
def bor (a : ℕ → Bool) (c0 : Bool) : ℕ → Bool
  | 0 => c0
  | j + 1 => (!a j) && bor a c0 j
theorem bor_sum (a : ℕ → Bool) (c0 : Bool) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((a j ^^ bor a c0 j).toNat : ℤ) * 2 ^ j) =
      (∑ j ∈ Finset.range k, ((a j).toNat : ℤ) * 2 ^ j) - (c0.toNat : ℤ) +
        ((bor a c0 k).toNat : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp [bor]
  | succ k ih =>
    simp only [Finset.sum_range_succ, bor]
    have e : ((a k ^^ bor a c0 k).toNat : ℤ) =
        (a k).toNat - (bor a c0 k).toNat + 2 * ((!a k && bor a c0 k).toNat : ℤ) := by
      cases a k <;> cases bor a c0 k <;> simp
    rw [pow_succ, ih]
    linear_combination (2 : ℤ) ^ k * e
theorem bits_int (n K : ℕ) (h : n < 2 ^ K) :
    (n : ℤ) = ∑ j ∈ Finset.range K, ((n.testBit j).toNat : ℤ) * 2 ^ j := by
  conv_lhs => rw [eq_bits n K h]
  push_cast; rfl
def okW : Op → Bool
  | .getIA _ => false
  | .getDA _ => false
  | .pop _ => false
  | _ => true
theorem apply_bnd {x : List Bool} {W : ℕ} (hW : 1 ≤ W) (o : Op) (ho : okW o = true) (st : St)
    (hb : ∀ i, st.w i < 2 ^ W) : ∀ i, (o.apply x W st).w i < 2 ^ W := by
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hp : 0 < 2 ^ W := by positivity
  intro i
  cases o <;> simp only [okW, Bool.false_eq_true] at ho <;> simp only [Op.apply, set_w] <;>
    (try split_ifs) <;> (try exact hb _) <;> (try omega) <;>
    (try exact Nat.mod_lt _ hp) <;> (try exact rdBits_lt' _ _ _)
  all_goals first
    | exact lt_of_le_of_lt (Nat.div_le_self _ _) (hb _)
    | exact Nat.and_lt_two_pow _ (hb _)
    | exact Nat.or_lt_two_pow (hb _) (hb _)
    | exact Nat.xor_lt_two_pow (hb _) (hb _)
    | exact hb i
theorem apply_dlen {x : List Bool} {W : ℕ} (o : Op) (st : St) :
    (o.apply x W st).dirty.length = st.dirty.length := by
  cases o <;> simp [Op.apply, wrBits_length']
section
variable (P : EP)
theorem ectx_of (h : EHyp P) {st st' : St} (hc : ECtx P st)
    (hw : ∀ j : Wd, (j.val < 70 ∨ j.val = 107) → st'.w j = st.w j)
    (hb : ∀ i, st'.w i < 2 ^ P.W) (hl : st'.dirty.length = st.dirty.length) : ECtx P st' where
  inv := h.inv_stable st st' (fun j hj => hw j (Or.inl (by omega))) hl hc.inv
  bound := hb
  dlen := hl.trans hc.dlen
  w16 := (hw 16 (by decide)).trans hc.w16
  w17 := (hw 17 (by decide)).trans hc.w17
  w18 := (hw 18 (by decide)).trans hc.w18
  w19 := (hw 19 (by decide)).trans hc.w19
  w20 := (hw 20 (by decide)).trans hc.w20
  w64 := (hw 64 (by decide)).trans hc.w64
  w65 := (hw 65 (by decide)).trans hc.w65
  w66 := (hw 66 (by decide)).trans hc.w66
  w67 := (hw 67 (by decide)).trans hc.w67
  w68 := (hw 68 (by decide)).trans hc.w68
  w69 := (hw 69 (by decide)).trans hc.w69
  w107 := (hw 107 (by decide)).trans hc.w107
theorem W_pos (h : EHyp P) : 1 ≤ P.W := le_trans h.κ_le.1 h.κ_le.2
end
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
def sbn (x j : ℕ) (b : Bool) : ℕ := x - (x.testBit j).toNat * 2 ^ j + b.toNat * 2 ^ j
theorem sbn_testBit (x j : ℕ) (b : Bool) (t : ℕ) :
    (sbn x j b).testBit t = if t = j then b else x.testBit t := by
  have hx : x = 2 ^ j * (2 * (x / 2 ^ (j + 1)) + (x.testBit j).toNat) + x % 2 ^ j := by
    have h1 := Nat.div_add_mod x (2 ^ j)
    have h2 : x / 2 ^ j = 2 * (x / 2 ^ (j + 1)) + (x.testBit j).toNat := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (x / 2 ^ j) 2
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h] <;> omega
    rw [← h2]; omega
  have hs : sbn x j b = 2 ^ j * (2 * (x / 2 ^ (j + 1)) + b.toNat) + x % 2 ^ j := by
    unfold sbn
    conv_lhs => rw [hx]
    have : (2 ^ j * (2 * (x / 2 ^ (j + 1)) + (x.testBit j).toNat) + x % 2 ^ j).testBit j =
        x.testBit j := by rw [← hx]
    rw [this]
    have e : 2 ^ j * (2 * (x / 2 ^ (j + 1)) + (x.testBit j).toNat) =
        2 ^ j * (2 * (x / 2 ^ (j + 1))) + (x.testBit j).toNat * 2 ^ j := by ring
    rw [e]
    have e2 : 2 ^ j * (2 * (x / 2 ^ (j + 1)) + b.toNat) =
        2 ^ j * (2 * (x / 2 ^ (j + 1))) + b.toNat * 2 ^ j := by ring
    rw [e2]; omega
  have hr : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hb2 : ∀ (q : ℕ) (c : Bool) (k : ℕ), (2 * q + c.toNat).testBit k =
      if k = 0 then c else q.testBit (k - 1) := by
    intro q c k
    have := Nat.testBit_two_pow_mul_add q (show c.toNat < 2 ^ 1 by cases c <;> simp) k
    rw [pow_one] at this
    rw [this]
    rcases k with _ | k
    · cases c <;> simp
    · simp
  rw [hs, Nat.testBit_two_pow_mul_add _ hr]
  conv_rhs => rw [hx, Nat.testBit_two_pow_mul_add _ hr]
  split_ifs with h1 h2 h2 <;> (try omega)
  all_goals first | rfl | (simp [h2]; cases b <;> rfl) | simp [h2] |
    (rw [hb2, hb2]; simp [show t - j ≠ 0 by omega])
variable (P : EP)
structure KS (st : St) : Prop where
  bound : ∀ i, st.w i < 2 ^ P.W
  dlen : st.dirty.length = P.len
  w19 : st.w 19 = P.κ
  w20 : st.w 20 = P.base
  w64 : st.w 64 = P.WB
  w65 : st.w 65 = P.KB
  w68 : st.w 68 = 2 ^ P.W - 1
  w69 : st.w 69 = 2 ^ P.WB
  w107 : st.w 107 = 1
theorem KS.of_ectx {st : St} (h : ECtx P st) : KS P st :=
  ⟨h.bound, h.dlen, h.w19, h.w20, h.w64, h.w65, h.w68, h.w69, h.w107⟩
abbrev KW (j : Wd) : Prop := j.val = 19 ∨ j.val = 20 ∨ (64 ≤ j.val ∧ j.val < 70) ∨ j.val = 107
theorem KS.mk' {st st' : St} (hk : KS P st) (hb : ∀ i, st'.w i < 2 ^ P.W)
    (hl : st'.dirty.length = st.dirty.length) (hw : ∀ j : Wd, KW j → st'.w j = st.w j) :
    KS P st' where
  bound := hb
  dlen := hl.trans hk.dlen
  w19 := (hw 19 (by decide)).trans hk.w19
  w20 := (hw 20 (by decide)).trans hk.w20
  w64 := (hw 64 (by decide)).trans hk.w64
  w65 := (hw 65 (by decide)).trans hk.w65
  w68 := (hw 68 (by decide)).trans hk.w68
  w69 := (hw 69 (by decide)).trans hk.w69
  w107 := (hw 107 (by decide)).trans hk.w107
theorem clog_lt (n : ℕ) (hn : 1 ≤ n) : Nat.clog 2 n < n := by
  have h1 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have h2 : Nat.clog 2 n ≤ n - 1 := Nat.clog_le_of_le_pow (by omega)
  omega
theorem WB_lt (h : EHyp P) : P.WB < P.W := clog_lt _ (W_pos P h)
theorem KB_lt (h : EHyp P) : P.KB < P.W :=
  lt_of_le_of_lt (Nat.clog_mono_right 2 h.κ_le.2) (WB_lt P h)
theorem base3 (h : EHyp P) : P.base + 3 * P.W ≤ P.len := by
  have := h.space
  unfold evalSpace at this
  omega
theorem shl_pre (h : EHyp P) {st : St} (hk : KS P st) (k : Wd) (hk' : k = 64 ∨ k = 65) :
    (∀ i, st.w i < 2 ^ P.W) ∧ st.w 20 + st.w k + P.W ≤ st.dirty.length ∧
      st.dirty.length < 2 ^ P.W := by
  have h1 := WB_lt P h
  have h2 := KB_lt P h
  have h3 := base3 P h
  refine ⟨hk.bound, ?_, hk.dlen ▸ h.len_lt⟩
  rcases hk' with rfl | rfl
  · rw [hk.w20, hk.w64, hk.dlen]; omega
  · rw [hk.w20, hk.w65, hk.dlen]; omega
structure PReg (nm : ℕ → MN) (ad : ℕ → ℕ) : Prop where
  ad_lt : ∀ j, j < P.κ → ad j + P.W ≤ P.len
  read : ∀ Dt : List Bool, Dt.length = P.len → ∀ j, j < P.κ →
    rdBits Dt (ad j) P.W =
      ∑ s ∈ Finset.range P.W, ((P.dec Dt (nm s)).toNat.testBit j).toNat * 2 ^ s
  write : ∀ Dt : List Bool, Dt.length = P.len → ∀ j, j < P.κ → ∀ u : ℕ,
    (∀ s, s < P.W → P.dec (wrBits Dt (ad j) P.W u) (nm s) =
        (sbn (P.dec Dt (nm s)).toNat j (u.testBit s) : ℤ)) ∧
      (∀ n, (∀ s, s < P.W → n ≠ nm s) → P.dec (wrBits Dt (ad j) P.W u) n = P.dec Dt n) ∧
      P.frame Dt (wrBits Dt (ad j) P.W u)
  canon : ∀ (Dt : List Bool) s, 0 ≤ P.dec Dt (nm s) ∧ P.dec Dt (nm s) < 2 ^ P.κ
theorem PReg.testBit_read {nm : ℕ → MN} {ad : ℕ → ℕ} (hR : PReg P nm ad) (Dt : List Bool)
    (hl : Dt.length = P.len) (j : ℕ) (hj : j < P.κ) (s : ℕ) (hs : s < P.W) :
    (rdBits Dt (ad j) P.W).testBit s = (P.dec Dt (nm s)).toNat.testBit j := by
  rw [hR.read Dt hl j hj, testBit_lanes]; simp [hs]
theorem PReg.val_bits {nm : ℕ → MN} {ad : ℕ → ℕ} (hR : PReg P nm ad) (Dt : List Bool) (s : ℕ) :
    P.dec Dt (nm s) =
      ∑ t ∈ Finset.range P.κ, (((P.dec Dt (nm s)).toNat.testBit t).toNat : ℤ) * 2 ^ t := by
  obtain ⟨h0, h1⟩ := hR.canon Dt s
  have hlt : (P.dec Dt (nm s)).toNat < 2 ^ P.κ := by
    have : ((P.dec Dt (nm s)).toNat : ℤ) < 2 ^ P.κ := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  conv_lhs => rw [← Int.toNat_of_nonneg h0]
  exact bits_int _ _ hlt
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem frame_trans' {D1 D2 D3 : List Bool} (h1 : P.frame D1 D2) (h2 : P.frame D2 D3) :
    P.frame D1 D3 :=
  ⟨h2.1.trans h1.1, fun p hp => (h2.2 p hp).trans (h1.2 p hp)⟩
theorem frame_refl' (D : List Bool) : P.frame D D := ⟨rfl, fun _ _ => rfl⟩
def carf (pos : Bool) (A : ℕ → Bool) (c0 : Bool) : ℕ → Bool :=
  if pos then rip A (fun _ => false) c0 else bor A c0
theorem carf_zero (pos : Bool) (A : ℕ → Bool) (c0 : Bool) : carf pos A c0 0 = c0 := by
  cases pos <;> rfl
theorem carf_succ (pos : Bool) (A : ℕ → Bool) (c0 : Bool) (j : ℕ) :
    carf pos A c0 (j + 1) = ((if pos then A j else !A j) && carf pos A c0 j) := by
  cases pos <;> simp only [carf, rip, bor, if_true, Bool.false_eq_true, if_false] <;>
    cases A j <;> simp
theorem carf_sum (pos : Bool) (A : ℕ → Bool) (c0 : Bool) (k : ℕ) :
    (∑ t ∈ Finset.range k, ((A t ^^ carf pos A c0 t).toNat : ℤ) * 2 ^ t) ≡
      (∑ t ∈ Finset.range k, ((A t).toNat : ℤ) * 2 ^ t) + sg pos * (c0.toNat : ℤ)
        [ZMOD 2 ^ k] := by
  cases pos
  · have := bor_sum A c0 k
    simp only [carf, Bool.false_eq_true, if_false, sg] at this ⊢
    rw [this]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-((bor A c0 k).toNat : ℤ), by ring⟩
  · have := rip_sum A (fun _ => false) c0 k
    simp only [carf, if_true, sg, Bool.xor_false, Bool.toNat_false, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero] at this ⊢
    apply Int.modEq_iff_dvd.mpr
    exact ⟨((rip A (fun _ => false) c0 k).toNat : ℤ), by linarith⟩
abbrev IncKeep (j : Wd) : Prop :=
  j.val < 108 ∧ j.val ≠ 93 ∧ j.val ≠ 95 ∧ j.val ≠ 97 ∧ j.val ≠ 98 ∧ j.val ≠ 100 ∧ j.val ≠ 101
theorem carry_rt (pos : Bool) (s : St) :
    RT P.x P.W P.S
      (if pos then .op (.band 101 100 97) else seqs [.op (.bxor 101 100 68), .op (.band 101 101 97)])
      s (fun s' => s'.w 101 = (if pos then s.w 100 &&& s.w 97 else (s.w 100 ^^^ s.w 68) &&& s.w 97) ∧
        (∀ j : Wd, j ≠ 101 → s'.w j = s.w j) ∧ s'.dirty = s.dirty ∧ s'.da = s.da ∧
        s'.stk = s.stk) (2 * opCost P.W P.S) := by
  cases pos
  · simp only [Bool.false_eq_true, if_false]
    refine RT.opB (by trivial) (RT.opL (by trivial) ?_ (by omega)) (by omega)
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · simp [Op.apply, set_w]
    · intro j hj; simp [Op.apply, set_w, hj]
  · simp only [if_true]
    refine RT.opL (by trivial) ⟨?_, ?_, rfl, rfl, rfl⟩ (by omega)
    · simp [Op.apply, set_w]
    · intro j hj; simp [Op.apply, set_w, hj]
section
variable (pos : Bool) (addr : Prog) (nm : ℕ → MN) (ad : ℕ → ℕ) (cA : ℕ) (st0 : St)
def IncInv (s : St) : Prop :=
  KS P s ∧ s.w 95 ≤ P.κ ∧ s.w 93 = (if s.w 95 < P.κ then 1 else 0) ∧
    (∀ j : Wd, IncKeep j → s.w j = st0.w j) ∧ s.stk = st0.stk ∧ P.frame st0.dirty s.dirty ∧
    (∀ n, (∀ l, l < P.W → n ≠ nm l) → P.dec s.dirty n = P.dec st0.dirty n) ∧
    (∀ l, l < P.W → ∀ t, (P.dec s.dirty (nm l)).toNat.testBit t =
      if t < s.w 95 then
        ((P.dec st0.dirty (nm l)).toNat.testBit t ^^
          carf pos (fun t => (P.dec st0.dirty (nm l)).toNat.testBit t) ((st0.w 97).testBit l) t)
      else (P.dec st0.dirty (nm l)).toNat.testBit t) ∧
    (∀ l, l < P.W → (s.w 97).testBit l =
      carf pos (fun t => (P.dec st0.dirty (nm l)).toNat.testBit t) ((st0.w 97).testBit l)
        (s.w 95))
end
def AddrOK (addr : Prog) (ad : ℕ → ℕ) (cA : ℕ) (st0 : St) : Prop :=
  ∀ s : St, KS P s → (∀ j : Wd, IncKeep j → s.w j = st0.w j) → s.w 95 < P.κ →
    RT P.x P.W P.S addr s (fun s' => s'.w 98 = ad (s.w 95) ∧ s'.dirty = s.dirty ∧
      (∀ j : Wd, j ≠ 98 → j.val < 108 → s'.w j = s.w j) ∧ s'.stk = s.stk ∧
      ∀ i, s'.w i < 2 ^ P.W) cA
theorem inc_body (h : EHyp P) (pos : Bool) (addr : Prog) (nm : ℕ → MN) (ad : ℕ → ℕ)
    (hR : PReg P nm ad) (cA : ℕ) (st0 : St) (hA : AddrOK P addr ad cA st0) (s : St)
    (hI : IncInv P pos nm st0 s) (h93 : s.w 93 % 2 = 1) :
    RT P.x P.W P.S (seqs [addr, .op (.setDA 98), .op (.loadD 100),
      (if pos then .op (.band 101 100 97) else seqs [.op (.bxor 101 100 68), .op (.band 101 101 97)]),
      .op (.bxor 100 100 97), .op (.copy 97 101), .op (.storeD 100),
      .op (.inc 95), .op (.lt 93 95 19)]) s
      (fun s' => IncInv P pos nm st0 s' ∧ P.κ - s'.w 95 < P.κ - s.w 95)
      (cA + 9 * opCost P.W P.S) := by
  obtain ⟨hk, hj, h93', hkeep, hstk, hfr, hoth, hlane, hcar⟩ := hI
  set j := s.w 95 with hjdef
  have hjk : j < P.κ := by
    by_contra hc; rw [h93', if_neg hc] at h93; simp at h93
  have hW1 := W_pos P h
  refine RT.prgB (hA s hk hkeep hjk) ?_ (by omega)
  rintro s1 ⟨h98, hd1, hw1, hstk1, hb1⟩
  rw [← hjdef] at h98
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.prgB (carry_rt P pos _) ?_ (by omega))
    (by omega)) (by omega)
  rintro s2 ⟨h101, hw2, hd2, hda2, hstk2⟩
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opL (by trivial) ?_ (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hκW := h.κ_le.2
  have hD0 : s.dirty.length = P.len := hk.dlen
  have hadj := hR.ad_lt j hjk
  have e100 : s2.w 100 = rdBits s.dirty (ad j) P.W := by
    rw [hw2 100 (by decide)]; simp [Op.apply, set_w, hd1, h98]
  have e97 : s2.w 97 = s.w 97 := by
    rw [hw2 97 (by decide)]; simp [Op.apply, set_w]; exact hw1 97 (by decide) (by decide)
  have e68 : s2.w 68 = 2 ^ P.W - 1 := by
    rw [hw2 68 (by decide)]; simp [Op.apply, set_w]; rw [hw1 68 (by decide) (by decide)]; exact hk.w68
  have eda : s2.da = ad j := by rw [hda2]; simp [Op.apply, h98]
  have edd : s2.dirty = s.dirty := by rw [hd2]; simp [Op.apply, hd1]
  have hbA : ∀ i, (Op.apply P.x P.W (Op.apply P.x P.W s1 (.setDA 98)) (.loadD 100)).w i < 2 ^ P.W :=
    apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hb1)
  have hb2 : ∀ i, s2.w i < 2 ^ P.W := by
    intro i
    by_cases hi : i = 101
    · subst hi; rw [h101]
      cases pos <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
        exact Nat.and_lt_two_pow _ (hbA 97)
    · rw [hw2 i hi]; exact hbA i
  have e95 : s2.w 95 = j := by
    rw [hw2 95 (by decide)]; simp [Op.apply, set_w]; exact hw1 95 (by decide) (by decide)
  have e19 : s2.w 19 = P.κ := by
    rw [hw2 19 (by decide)]; simp [Op.apply, set_w]; rw [hw1 19 (by decide) (by decide)]; exact hk.w19
  have hj1 : j + 1 < 2 ^ P.W := lt_of_le_of_lt (by omega : j + 1 ≤ P.W) Nat.lt_two_pow_self
  set u := rdBits s.dirty (ad j) P.W ^^^ s.w 97 with hu
  set s3 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
    (Op.apply P.x P.W s2 (.bxor 100 100 97)) (.copy 97 101)) (.storeD 100)) (.inc 95))
    (.lt 93 95 19) with hs3
  have e3d : s3.dirty = wrBits s.dirty (ad j) P.W u := by
    simp [hs3, Op.apply, set_w, edd, eda, e100, e97, hu]
  have e3_95 : s3.w 95 = j + 1 := by
    simp [hs3, Op.apply, set_w, e95]; exact Nat.mod_eq_of_lt hj1
  have e3_93 : s3.w 93 = if j + 1 < P.κ then 1 else 0 := by
    simp [hs3, Op.apply, set_w, e95, e19, Nat.mod_eq_of_lt hj1]
  have e3_97 : s3.w 97 = s2.w 101 := by simp [hs3, Op.apply, set_w]
  have e3w : ∀ j' : Wd, j' ≠ 93 → j' ≠ 95 → j' ≠ 97 → j' ≠ 100 → s3.w j' = s2.w j' := by
    intro j' a1 a2 a3 a4; simp [hs3, Op.apply, set_w, a1, a2, a3, a4]
  have e3stk : s3.stk = s.stk := by simp [hs3, Op.apply, hstk2, hstk1]
  have hb3 : ∀ i, s3.w i < 2 ^ P.W := apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
    (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hb2))))
  have hkw : ∀ j' : Wd, IncKeep j' → s3.w j' = s.w j' := by
    intro j' hj'
    have a : j' ≠ 93 ∧ j' ≠ 95 ∧ j' ≠ 97 ∧ j' ≠ 100 ∧ j' ≠ 101 ∧ j' ≠ 98 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; revert hj'; decide)
    rw [e3w j' a.1 a.2.1 a.2.2.1 a.2.2.2.1, hw2 j' a.2.2.2.2.1]
    simp [Op.apply, set_w, a.2.2.2.1]
    exact hw1 j' a.2.2.2.2.2 hj'.1
  have hub : ∀ l, l < P.W → u.testBit l =
      ((P.dec st0.dirty (nm l)).toNat.testBit j ^^
        carf pos (fun t => (P.dec st0.dirty (nm l)).toNat.testBit t) ((st0.w 97).testBit l) j) := by
    intro l hl
    rw [hu, Nat.testBit_xor, PReg.testBit_read P hR s.dirty hD0 j hjk l hl, hlane l hl j,
      if_neg (lt_irrefl _), hcar l hl]
  obtain ⟨hwl, hwo, hwf⟩ := hR.write s.dirty hD0 j hjk u
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine KS.mk' P hk hb3 ?_ ?_
    · rw [e3d, wrBits_length']
    · intro j' hj'
      exact hkw j' ⟨by revert hj'; decide +revert, by revert hj'; decide +revert,
        by revert hj'; decide +revert, by revert hj'; decide +revert,
        by revert hj'; decide +revert, by revert hj'; decide +revert,
        by revert hj'; decide +revert⟩
  · rw [e3_95]; omega
  · rw [e3_93, e3_95]
  · intro j' hj'; rw [hkw j' hj']; exact hkeep j' hj'
  · rw [e3stk, hstk]
  · rw [e3d]; exact frame_trans' P hfr hwf
  · intro n hn; rw [e3d, hwo n hn]; exact hoth n hn
  · intro l hl t
    rw [e3d, hwl l hl, Int.toNat_natCast, sbn_testBit, e3_95]
    by_cases ht : t = j
    · subst ht; rw [if_pos rfl, if_pos (by omega), hub l hl]
    · rw [if_neg ht, hlane l hl t]
      by_cases ht2 : t < j
      · rw [if_pos ht2, if_pos (by omega)]
      · rw [if_neg ht2, if_neg (by omega)]
  · intro l hl
    rw [e3_97, e3_95, h101, carf_succ, ← hcar l hl]
    have h1 : (Op.apply P.x P.W (Op.apply P.x P.W s1 (.setDA 98)) (.loadD 100)).w 100 =
        rdBits s.dirty (ad j) P.W := by simp [Op.apply, set_w, hd1, h98]
    have h2 : (Op.apply P.x P.W (Op.apply P.x P.W s1 (.setDA 98)) (.loadD 100)).w 97 = s.w 97 := by
      simp [Op.apply, set_w]; exact hw1 97 (by decide) (by decide)
    have h3 : (Op.apply P.x P.W (Op.apply P.x P.W s1 (.setDA 98)) (.loadD 100)).w 68 =
        2 ^ P.W - 1 := by
      simp [Op.apply, set_w]; rw [hw1 68 (by decide) (by decide)]; exact hk.w68
    rw [h1, h2, h3]
    have hrd := PReg.testBit_read P hR s.dirty hD0 j hjk l hl
    rw [hlane l hl j, if_neg (lt_irrefl _)] at hrd
    cases pos
    · simp only [Bool.false_eq_true, if_false, Nat.testBit_and, Nat.testBit_xor, hrd,
        Nat.testBit_two_pow_sub_one, decide_eq_true hl, Bool.xor_true]
    · simp only [if_true, Nat.testBit_and, hrd]
  · rw [e3_95]; omega
theorem incPlanes_rt (h : EHyp P) (pos : Bool) (addr : Prog) (nm : ℕ → MN) (ad : ℕ → ℕ)
    (hR : PReg P nm ad) (cA : ℕ) (st0 : St) (hA : AddrOK P addr ad cA st0) (hk : KS P st0) :
    RT P.x P.W P.S (incPlanes pos addr) st0 (fun s =>
      (∀ l, l < P.W → P.dec s.dirty (nm l) ≡
        P.dec st0.dirty (nm l) + sg pos * (((st0.w 97).testBit l).toNat : ℤ) [ZMOD 2 ^ P.κ]) ∧
      (∀ n, (∀ l, l < P.W → n ≠ nm l) → P.dec s.dirty n = P.dec st0.dirty n) ∧
      P.frame st0.dirty s.dirty ∧ KS P s ∧ (∀ j : Wd, IncKeep j → s.w j = st0.w j) ∧
      s.stk = st0.stk)
      (2 * opCost P.W P.S + (P.κ + 1) * (cA + 9 * opCost P.W P.S + ctlCost)) := by
  have hW1 := W_pos P h
  have hκW := h.κ_le.2
  unfold incPlanes
  refine RT.opB (by trivial) (RT.opB (by trivial) ?_ (by omega)) (by omega)
  set s1 := Op.apply P.x P.W (Op.apply P.x P.W st0 (.zero 95)) (.lt 93 95 19) with hs1
  have e95 : s1.w 95 = 0 := by simp [hs1, Op.apply, set_w]
  have e93 : s1.w 93 = if 0 < P.κ then 1 else 0 := by
    simp [hs1, Op.apply, set_w, hk.w19]
  have hI1 : IncInv P pos nm st0 s1 := by
    refine ⟨KS.mk' P hk (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk.bound))
      (by simp [hs1, Op.apply]) (fun j hj => ?_), by omega, by rw [e93, e95], fun j hj => ?_,
      by simp [hs1, Op.apply], by simp only [hs1, Op.apply]; exact frame_refl' P _,
      fun n _ => by simp [hs1, Op.apply], fun l _ t => ?_, fun l _ => ?_⟩
    · have a : j ≠ 93 ∧ j ≠ 95 := ⟨by intro e; subst e; revert hj; decide,
        by intro e; subst e; revert hj; decide⟩
      simp [hs1, Op.apply, set_w, a.1, a.2]
    · have a : j ≠ 93 ∧ j ≠ 95 := ⟨by intro e; subst e; revert hj; decide,
        by intro e; subst e; revert hj; decide⟩
      simp [hs1, Op.apply, set_w, a.1, a.2]
    · rw [e95]; simp [hs1, Op.apply]
    · rw [e95, carf_zero]; simp [hs1, Op.apply, set_w]
  rw [seqs_one]
  refine RT.mono (RT.loop (IncInv P pos nm st0) (fun s => P.κ - s.w 95) _
    (fun s hI h93 => inc_body P h pos addr nm ad hR cA st0 hA s hI h93) s1 hI1) ?_ ?_
  · rintro s ⟨⟨hk', hj, h93', hkeep, hstk, hfr, hoth, hlane, -⟩, h93⟩
    have hjk : s.w 95 = P.κ := by
      by_contra hc
      rw [h93', if_pos (by omega)] at h93; simp at h93
    refine ⟨fun l hl => ?_, hoth, hfr, hk', hkeep, hstk⟩
    rw [PReg.val_bits P hR s.dirty l, PReg.val_bits P hR st0.dirty l]
    have : ∀ t ∈ Finset.range P.κ, ((((P.dec s.dirty (nm l)).toNat.testBit t).toNat : ℤ) * 2 ^ t) =
        ((((P.dec st0.dirty (nm l)).toNat.testBit t ^^
          carf pos (fun t => (P.dec st0.dirty (nm l)).toNat.testBit t) ((st0.w 97).testBit l) t)
          ).toNat : ℤ) * 2 ^ t := by
      intro t ht
      rw [hlane l hl t, if_pos (by rw [hjk]; exact Finset.mem_range.mp ht)]
    rw [Finset.sum_congr rfl this]
    exact carf_sum pos _ _ _
  · rw [e95]; simp only [Nat.sub_zero]; omega
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem shl_eq {a k W : ℕ} (h : a * 2 ^ k < 2 ^ W) : (a <<< k) % 2 ^ W = a * 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
theorem outPlaneAddr_ok (h : EHyp P) (st0 : St) (A : ℕ) (h78 : st0.w 78 = A)
    (hA : A + P.κ * 2 ^ P.WB ≤ P.len) :
    AddrOK P outPlaneAddr (fun j => A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) (17 * opCost P.W P.S)
      st0 := by
  intro s hk hkeep hj
  have hlen := h.len_lt
  unfold outPlaneAddr
  refine RT.prgB (RT.of_spec (shlV_spec P.x P.W P.S 98 95 64 (by decide) (by decide) (by decide))
    (shl_pre P h hk 64 (Or.inl rfl))) ?_ (by omega)
  rintro s1 ⟨h98, hw1, hd1, -, hstk1, hb1⟩
  refine RT.opL (by trivial) ⟨?_, ?_, ?_, ?_, ?_⟩ (by omega)
  · have hle : s.w 95 * 2 ^ P.WB ≤ P.κ * 2 ^ P.WB := Nat.mul_le_mul_right _ hj.le
    have h78' : s1.w 78 = A := by
      rw [hw1 78 (by decide) (by decide), hkeep 78 (by decide), h78]
    simp only [Op.apply, set_w, if_pos rfl, h98, hk.w64, h78']
    rw [shl_eq (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [if_true]; ring
  · simp [Op.apply, hd1]
  · intro j hj1 hj2; simp [Op.apply, set_w, hj1]; exact hw1 j hj1 hj2
  · simp [Op.apply, hstk1]
  · exact apply_bnd (W_pos P h) _ rfl _ hb1
theorem hlpPlaneAddr_ok (h : EHyp P) (st0 : St) (A v : ℕ) (h78 : st0.w 78 = A)
    (h96 : st0.w 96 = v) (hA : A + ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ P.len) :
    AddrOK P hlpPlaneAddr (fun j => A + ((v + 1) * 2 ^ P.KB + j) * 2 ^ P.WB)
      (36 * opCost P.W P.S) st0 := by
  intro s hk hkeep hj
  have hlen := h.len_lt
  have hW1 := W_pos P h
  have h96' : s.w 96 = v := by rw [hkeep 96 (by decide), h96]
  have hpow : 1 ≤ 2 ^ P.WB := Nat.one_le_two_pow
  have hle1 : (v + 1) * 2 ^ P.KB ≤ ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hpow)
  have hv1 : v + 1 < 2 ^ P.W := by
    have : v + 1 ≤ (v + 1) * 2 ^ P.KB := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    omega
  unfold hlpPlaneAddr
  refine RT.opB (by trivial) (RT.opB (by trivial) ?_ (by omega)) (by omega)
  set s2 := Op.apply P.x P.W (Op.apply P.x P.W s (.copy 98 96)) (.inc 98) with hs2
  have hk2 : KS P s2 := KS.mk' P hk (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk.bound))
    (by simp [hs2, Op.apply]) (fun j hj => by
      have : j ≠ 98 := by intro e; subst e; revert hj; decide
      simp [hs2, Op.apply, set_w, this])
  have e98 : s2.w 98 = v + 1 := by
    simp [hs2, Op.apply, set_w, h96']; exact Nat.mod_eq_of_lt hv1
  refine RT.prgB (RT.of_spec (shlV_spec P.x P.W P.S 98 98 65 (by decide) (by decide) (by decide))
    (shl_pre P h hk2 65 (Or.inr rfl))) ?_ (by omega)
  rintro s3 ⟨h98a, hw3, hd3, -, hstk3, hb3⟩
  rw [e98, hk2.w65, shl_eq (by omega)] at h98a
  have hk3 : KS P s3 := KS.mk' P hk2 hb3 (by rw [hd3]) (fun j hj => hw3 j
    (by intro e; subst e; revert hj; decide) (by revert hj; decide +revert))
  refine RT.opB (by trivial) ?_ (by omega)
  set s4 := Op.apply P.x P.W s3 (.add 98 98 95) with hs4
  have hk4 : KS P s4 := KS.mk' P hk3 (apply_bnd hW1 _ rfl _ hb3) (by simp [hs4, Op.apply])
    (fun j hj => by
      have : j ≠ 98 := by intro e; subst e; revert hj; decide
      simp [hs4, Op.apply, set_w, this])
  have e95 : s3.w 95 = s.w 95 := by
    rw [hw3 95 (by decide) (by decide)]; simp [hs2, Op.apply, set_w]
  have e98b : s4.w 98 = (v + 1) * 2 ^ P.KB + s.w 95 := by
    have : (v + 1) * 2 ^ P.KB + s.w 95 ≤ ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hpow)
    simp [hs4, Op.apply, set_w, h98a, e95]; exact Nat.mod_eq_of_lt (by omega)
  refine RT.prgB (RT.of_spec (shlV_spec P.x P.W P.S 98 98 64 (by decide) (by decide) (by decide))
    (shl_pre P h hk4 64 (Or.inl rfl))) ?_ (by omega)
  rintro s5 ⟨h98c, hw5, hd5, -, hstk5, hb5⟩
  have hle : ((v + 1) * 2 ^ P.KB + s.w 95) * 2 ^ P.WB ≤
      ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB := Nat.mul_le_mul_right _ (by omega)
  rw [e98b, hk4.w64, shl_eq (by omega)] at h98c
  refine RT.opL (by trivial) ⟨?_, ?_, ?_, ?_, ?_⟩ (by omega)
  · have h78' : s5.w 78 = A := by
      rw [hw5 78 (by decide) (by decide)]
      simp [hs4, Op.apply, set_w]
      rw [hw3 78 (by decide) (by decide)]
      simp [hs2, Op.apply, set_w]
      rw [hkeep 78 (by decide), h78]
    simp only [Op.apply, set_w, if_pos rfl, h98c, h78']
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [if_true]; ring
  · simp [Op.apply, hd5, hs4, hd3, hs2]
  · intro j hj1 hj2
    simp [Op.apply, set_w, hj1]
    rw [hw5 j hj1 hj2]; simp [hs4, Op.apply, set_w, hj1]
    rw [hw3 j hj1 hj2]; simp [hs2, Op.apply, set_w, hj1]
  · simp [Op.apply, hstk5, hs4, hstk3, hs2]
  · exact apply_bnd hW1 _ rfl _ hb5
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem testBit_ones (W l : ℕ) (hl : l < W) : (2 ^ W - 1).testBit l = true := by
  rw [Nat.testBit_two_pow_sub_one]; simp [hl]
theorem bcast_val (W b : ℕ) (hb : b ≤ 1) (l : ℕ) (hl : l < W) :
    (if b = 1 then 2 ^ W - 1 else 0).testBit l = b.testBit 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> subst h <;>
    simp [testBit_ones W l hl]
theorem maskV_rt (h : EHyp P) (v : Wd) (hv : v.val = 96 ∨ v.val = 104) (s : St) (hk : KS P s) :
    RT P.x P.W P.S (maskV 99 v) s (fun s' =>
      (∀ l, l < P.W → (s'.w 99).testBit l =
        (((s.w 90).testBit l == (s.w v).testBit 0) && ((s.w 91).testBit l == (s.w v).testBit 1))) ∧
      (∀ j : Wd, j ≠ 99 → j ≠ 105 → j ≠ 106 → s'.w j = s.w j) ∧ s'.dirty = s.dirty ∧
      s'.da = s.da ∧ s'.stk = s.stk ∧ ∀ i, s'.w i < 2 ^ P.W) (12 * opCost P.W P.S) := by
  have hW1 := W_pos P h
  have hvn : v ≠ 105 ∧ v ≠ 106 ∧ v ≠ 99 := by
    rcases hv with e | e <;> refine ⟨?_, ?_, ?_⟩ <;> intro e' <;> subst e' <;> simp at e
  unfold maskV
  refine RT.opB (by trivial) ?_ (by omega)
  set s1 := Op.apply P.x P.W s (.band 105 v 107) with hs1
  have hb1 : ∀ i, s1.w i < 2 ^ P.W := apply_bnd hW1 _ rfl _ hk.bound
  have e105 : s1.w 105 = ((s.w v).testBit 0).toNat := by
    simp only [hs1, Op.apply, set_w, if_pos rfl, hk.w107, Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (s.w v) with e | e <;> simp [e]
  refine RT.prgB (RT.of_spec (bcast_spec P.x P.W P.S 106 105) ⟨hb1, by
    rw [e105]; exact Bool.toNat_le _⟩) ?_ (by omega)
  rintro s2 ⟨h106, hw2, hd2, hda2, -, hstk2, hb2⟩
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opB (by trivial) ?_ (by omega)) (by omega)) (by omega)) (by omega)
  set s3 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W s2
    (.bxor 106 106 68)) (.bxor 105 90 106)) (.shr 106 v)) (.band 106 106 107) with hs3
  have hb3 : ∀ i, s3.w i < 2 ^ P.W := apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
    (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hb2)))
  have w2 : ∀ j : Wd, j ≠ 105 → j ≠ 106 → s2.w j = s.w j := by
    intro j a b; rw [hw2 j b]; simp [hs1, Op.apply, set_w, a]
  have e106 : s3.w 106 = ((s.w v).testBit 1).toNat := by
    simp [hs3, Op.apply, set_w, hvn.1, hvn.2.1, w2 v hvn.1 hvn.2.1, w2 107 (by decide) (by decide),
      hk.w107]
    try simp only [Nat.and_one_is_mod]
    have : s.w v / 2 % 2 = ((s.w v).testBit 1).toNat := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (s.w v / 2) with e | e <;> simp [e]
    exact this
  refine RT.prgB (RT.of_spec (bcast_spec P.x P.W P.S 99 106) ⟨hb3, by
    rw [e106]; exact Bool.toNat_le _⟩) ?_ (by omega)
  rintro s4 ⟨h99, hw4, hd4, hda4, -, hstk4, hb4⟩
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opL (by trivial) ?_ (by omega))
    (by omega)) (by omega)
  have e105' : ∀ l, l < P.W → (s3.w 105).testBit l = ((s.w 90).testBit l == (s.w v).testBit 0) := by
    intro l hl
    have h68 : s2.w 68 = 2 ^ P.W - 1 := by rw [w2 68 (by decide) (by decide)]; exact hk.w68
    have h90 : s2.w 90 = s.w 90 := w2 90 (by decide) (by decide)
    have v105 : s3.w 105 = s.w 90 ^^^ ((if s1.w 105 = 1 then 2 ^ P.W - 1 else 0) ^^^ (2 ^ P.W - 1)) := by
      simp [hs3, Op.apply, set_w, h106, h68, h90]
    rw [v105, Nat.testBit_xor, Nat.testBit_xor, bcast_val _ _ (by rw [e105]; exact Bool.toNat_le _) l hl,
      e105, testBit_ones _ _ hl]
    cases (s.w 90).testBit l <;> cases (s.w v).testBit 0 <;> rfl
  have w4 : ∀ j : Wd, j ≠ 99 → j ≠ 105 → j ≠ 106 → s4.w j = s.w j := by
    intro j a b c; rw [hw4 j a]; simp [hs3, Op.apply, set_w, b, c]; exact w2 j b c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have h68 : s4.w 68 = 2 ^ P.W - 1 := by rw [w4 68 (by decide) (by decide) (by decide)]; exact hk.w68
    have h91 : s4.w 91 = s.w 91 := w4 91 (by decide) (by decide) (by decide)
    have h105 : s4.w 105 = s3.w 105 := hw4 105 (by decide)
    have v99 : (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W s4 (.bxor 99 99 68))
        (.bxor 99 91 99)) (.band 99 99 105)).w 99 =
        (s.w 91 ^^^ ((if s3.w 106 = 1 then 2 ^ P.W - 1 else 0) ^^^ (2 ^ P.W - 1))) &&& s3.w 105 := by
      simp [Op.apply, set_w, h99, h68, h91, h105]
    rw [v99, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      bcast_val _ _ (by rw [e106]; exact Bool.toNat_le _) l hl, e106, testBit_ones _ _ hl,
      e105' l hl]
    cases (s.w 91).testBit l <;> cases (s.w v).testBit 1 <;> cases (s.w 90).testBit l <;>
      cases (s.w v).testBit 0 <;> rfl
  · intro j a b c; simp [Op.apply, set_w, a]; exact w4 j a b c
  · simp [Op.apply, hd4, hs3, hd2, hs1]
  · simp [Op.apply, hda4, hs3, hda2, hs1]
  · simp [Op.apply, hstk4, hs3, hstk2, hs1]
  · exact apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hb4))
theorem mask_idx (b0 b1 : Bool) (v idx : ℕ) (hv : v < 4)
    (hidx : b0.toNat + 2 * b1.toNat = idx) :
    ((b0 == v.testBit 0) && (b1 == v.testBit 1)) = decide (idx = v) := by
  subst hidx
  interval_cases v <;> cases b0 <;> cases b1 <;> decide
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
structure VNode (ℓ i A : ℕ) : Prop where
  md_pos : 0 < P.C.md ℓ i
  md_le : P.C.md ℓ i ≤ 4
  md_dvd : P.C.md ℓ i ∣ 2 ^ P.W
  hlp : ∀ v, v < P.C.md ℓ i →
    PReg P (fun s => .hv ℓ i v s) (fun j => A + ((v + 1) * 2 ^ P.KB + j) * 2 ^ P.WB)
  out : PReg P (fun s => .out ℓ i s) (fun j => A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB)
  bnd : A + (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ P.len
theorem and_md (md n W : ℕ) (h : md ∣ 2 ^ W) : n &&& (md - 1) = n % md := by
  obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact Nat.and_two_pow_sub_one_eq_mod n t
abbrev W3 (j : Wd) : Prop :=
  j.val = 93 ∨ j.val = 94 ∨ j.val = 95 ∨ j.val = 96 ∨ j.val = 97 ∨ j.val = 98 ∨ j.val = 99 ∨
    j.val = 100 ∨ j.val = 101 ∨ j.val = 104 ∨ j.val = 105 ∨ j.val = 106
section
variable (ℓ i : ℕ) (pos : Bool) (idx : ℕ → ℕ) (st0 : St)
def m3 (v l : ℕ) : Bool := decide (idx l = (v + P.C.ex ℓ i) % P.C.md ℓ i) != P.C.pol ℓ i
def Inv3 (s : St) : Prop :=
  KS P s ∧ s.w 96 ≤ P.C.md ℓ i ∧ s.w 94 = (if s.w 96 < P.C.md ℓ i then 1 else 0) ∧
    (∀ j : Wd, j.val < 108 → ¬ W3 j → s.w j = st0.w j) ∧ s.stk = st0.stk ∧
    P.frame st0.dirty s.dirty ∧
    (∀ v l, v < P.C.md ℓ i → l < P.W → P.dec s.dirty (.hv ℓ i v l) ≡
      P.dec st0.dirty (.hv ℓ i v l) +
        (if v < s.w 96 then sg pos * ((m3 P ℓ i idx v l).toNat : ℤ) else 0) [ZMOD 2 ^ P.κ]) ∧
    (∀ n, (∀ v l, v < P.C.md ℓ i → l < P.W → n ≠ .hv ℓ i v l) →
      P.dec s.dirty n = P.dec st0.dirty n)
end
theorem polflip_rt (s : St) :
    RT P.x P.W P.S (.ite 83 (.op (.bxor 99 99 68)) skip) s (fun s' =>
      s'.w 99 = (if s.w 83 % 2 = 1 then s.w 99 ^^^ s.w 68 else s.w 99) ∧
      (∀ j : Wd, j ≠ 99 → s'.w j = s.w j) ∧ s'.dirty = s.dirty ∧ s'.da = s.da ∧
      s'.stk = s.stk) (opCost P.W P.S + ctlCost) := by
  rcases Nat.mod_two_eq_zero_or_one (s.w 83) with e | e
  · refine RT.iteF e (RT.op (by trivial) ⟨?_, ?_, rfl, rfl, rfl⟩)
    · simp [Op.apply, set_w, e]
    · intro j a; simp [Op.apply, set_w]; intro e; subst e; rfl
  · refine RT.iteT e (RT.op (by trivial) ⟨?_, ?_, rfl, rfl, rfl⟩)
    · simp [Op.apply, set_w, e]
    · intro j a; simp [Op.apply, set_w, a]
def c3 (P : EP) : ℕ :=
  30 * opCost P.W P.S + ctlCost +
    (2 * opCost P.W P.S + (P.κ + 1) * (36 * opCost P.W P.S + 9 * opCost P.W P.S + ctlCost))
theorem vecIII_body (h : EHyp P) (ℓ i A : ℕ) (hV : VNode P ℓ i A) (pos : Bool) (idx : ℕ → ℕ)
    (st0 : St) (h78 : st0.w 78 = A) (h81 : st0.w 81 = P.C.md ℓ i) (h82 : st0.w 82 = P.C.ex ℓ i)
    (h83 : st0.w 83 = (P.C.pol ℓ i).toNat) (h103 : st0.w 103 = P.C.md ℓ i - 1)
    (hex : P.C.ex ℓ i < P.C.md ℓ i)
    (hidx : ∀ l, l < P.W → ((st0.w 90).testBit l).toNat + 2 * ((st0.w 91).testBit l).toNat = idx l)
    (s : St) (hI : Inv3 P ℓ i pos idx st0 s) (h94 : s.w 94 % 2 = 1) :
    RT P.x P.W P.S (seqs [.op (.add 104 96 82), .op (.band 104 104 103), maskV 99 104,
      .ite 83 (.op (.bxor 99 99 68)) skip, .op (.copy 97 99),
      incPlanes pos hlpPlaneAddr, .op (.inc 96), .op (.lt 94 96 81)]) s
      (fun s' => Inv3 P ℓ i pos idx st0 s' ∧ P.C.md ℓ i - s'.w 96 < P.C.md ℓ i - s.w 96)
      (c3 P) := by
  obtain ⟨hk, hv, h94', hkeep, hstk, hfr, hhl, hoth⟩ := hI
  set v := s.w 96 with hvdef
  have hvm : v < P.C.md ℓ i := by
    by_contra hc; rw [h94', if_neg hc] at h94; simp at h94
  have hW1 := W_pos P h
  have fx : ∀ j : Wd, j.val < 108 → ¬ W3 j → s.w j = st0.w j := hkeep
  unfold c3
  refine RT.opB (by trivial) (RT.opB (by trivial) ?_ (by omega)) (by omega)
  set s1 := Op.apply P.x P.W (Op.apply P.x P.W s (.add 104 96 82)) (.band 104 104 103) with hs1
  have hk1 : KS P s1 := KS.mk' P hk (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk.bound))
    (by simp [hs1, Op.apply]) (fun j hj => by
      have : j ≠ 104 := by intro e; subst e; revert hj; decide
      simp [hs1, Op.apply, set_w, this])
  have e104 : s1.w 104 = (v + P.C.ex ℓ i) % P.C.md ℓ i := by
    simp [hs1, Op.apply, set_w, fx 82 (by decide) (by decide), h82,
      fx 103 (by decide) (by decide), h103]
    rw [and_md _ _ _ hV.md_dvd, Nat.mod_mod_of_dvd _ hV.md_dvd]
  have w1 : ∀ j : Wd, j ≠ 104 → s1.w j = s.w j := by
    intro j hj; simp [hs1, Op.apply, set_w, hj]
  refine RT.prgB (maskV_rt P h 104 (Or.inr rfl) s1 hk1) ?_ (by omega)
  rintro s2 ⟨h99, hw2, hd2, hda2, hstk2, hb2⟩
  have hk2 : KS P s2 := KS.mk' P hk1 hb2 (by rw [hd2]) (fun j hj => hw2 j
    (by intro e; subst e; revert hj; decide) (by intro e; subst e; revert hj; decide)
    (by intro e; subst e; revert hj; decide))
  refine RT.prgB (polflip_rt P s2) ?_ (by omega)
  rintro s3 ⟨h99b, hw3, hd3, hda3, hstk3⟩
  refine RT.opB (by trivial) ?_ (by omega)
  set s4 := Op.apply P.x P.W s3 (.copy 97 99) with hs4
  have w4 : ∀ j : Wd, j ≠ 97 → j ≠ 99 → j ≠ 104 → j ≠ 105 → j ≠ 106 →
      s4.w j = s.w j := by
    intro j a b c d e
    simp [hs4, Op.apply, set_w, a]
    rw [hw3 j b, hw2 j b d e, w1 j c]
  have hb3 : ∀ i, s3.w i < 2 ^ P.W := by
    intro i
    by_cases e : i = 99
    · subst e; rw [h99b]; split_ifs
      · exact Nat.xor_lt_two_pow (hb2 _) (hb2 _)
      · exact hb2 _
    · rw [hw3 i e]; exact hb2 i
  have hb4 : ∀ i, s4.w i < 2 ^ P.W := apply_bnd hW1 _ rfl _ hb3
  have hk4 : KS P s4 := KS.mk' P hk hb4 (by simp [hs4, Op.apply, hd3, hd2, hs1]) (fun j hj => by
    apply w4 <;> (intro e; subst e; revert hj; decide))
  have h97 : ∀ l, l < P.W → (s4.w 97).testBit l = m3 P ℓ i idx v l := by
    intro l hl
    have e97 : s4.w 97 = s3.w 99 := by simp [hs4, Op.apply, set_w]
    have h83' : s2.w 83 = (P.C.pol ℓ i).toNat := by
      rw [hw2 83 (by decide) (by decide) (by decide), w1 83 (by decide), fx 83 (by decide)
        (by decide), h83]
    have h68' : s2.w 68 = 2 ^ P.W - 1 := hk2.w68
    have h90 : s1.w 90 = st0.w 90 := by rw [w1 90 (by decide), fx 90 (by decide) (by decide)]
    have h91 : s1.w 91 = st0.w 91 := by rw [w1 91 (by decide), fx 91 (by decide) (by decide)]
    have hm := h99 l hl
    rw [h90, h91, e104] at hm
    have hlt : (v + P.C.ex ℓ i) % P.C.md ℓ i < 4 :=
      lt_of_lt_of_le (Nat.mod_lt _ hV.md_pos) hV.md_le
    rw [mask_idx _ _ _ _ hlt (hidx l hl)] at hm
    rw [e97, h99b, h83']
    unfold m3
    cases hp : P.C.pol ℓ i
    · simp [hm]
    · simp only [Bool.toNat_true, Nat.one_mod, if_true, Nat.testBit_xor, hm, h68',
        testBit_ones _ _ hl]
      try cases decide (idx l = (v + P.C.ex ℓ i) % P.C.md ℓ i) <;> rfl
  have hlen := h.len_lt
  have hpow : 0 < 2 ^ P.WB := by positivity
  have hbnd : A + ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ P.len := by
    have : ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by
        have := hV.md_le; omega)) _)
    have := hV.bnd; omega
  have h4 : 4 < 2 ^ P.W := by
    have := hV.bnd
    have : 4 * 2 ^ P.KB ≥ 4 := by have : 1 ≤ 2 ^ P.KB := Nat.one_le_two_pow; omega
    have : (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≥ 4 * 2 ^ P.KB + P.κ := Nat.le_mul_of_pos_right _ hpow
    omega
  have h78' : s4.w 78 = A := by
    rw [w4 78 (by decide) (by decide) (by decide) (by decide) (by decide),
      fx 78 (by decide) (by decide), h78]
  have h96' : s4.w 96 = v := w4 96 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd4 : s4.dirty = s.dirty := by simp [hs4, Op.apply, hd3, hd2, hs1]
  have hR := hV.hlp v hvm
  refine RT.prgB (incPlanes_rt P h pos hlpPlaneAddr _ _ hR _ s4
    (hlpPlaneAddr_ok P h s4 A v h78' h96' hbnd) hk4) ?_ (by omega)
  rintro s5 ⟨hinc, hoth5, hfr5, hk5, hkeep5, hstk5⟩
  rw [hd4] at hinc hoth5 hfr5
  refine RT.opB (by trivial) (RT.opL (by trivial) ?_ (by omega)) (by omega)
  set s6 := Op.apply P.x P.W (Op.apply P.x P.W s5 (.inc 96)) (.lt 94 96 81) with hs6
  have e96 : s6.w 96 = v + 1 := by
    have : s5.w 96 = v := by rw [hkeep5 96 (by decide), h96']
    simp [hs6, Op.apply, set_w, this]; exact Nat.mod_eq_of_lt (by have := hV.md_le; omega)
  have e81 : s5.w 81 = P.C.md ℓ i := by
    rw [hkeep5 81 (by decide), w4 81 (by decide) (by decide) (by decide) (by decide) (by decide),
      fx 81 (by decide) (by decide), h81]
  have e94 : s6.w 94 = if v + 1 < P.C.md ℓ i then 1 else 0 := by
    rw [← e96]; simp [hs6, Op.apply, set_w, e81]
  have hd6 : s6.dirty = s5.dirty := by simp [hs6, Op.apply]
  have hW3 : ∀ j : Wd, j.val < 108 → ¬ W3 j → s6.w j = st0.w j := by
    intro j hj hn
    have a : j ≠ 94 ∧ j ≠ 96 ∧ j ≠ 97 ∧ j ≠ 99 ∧ j ≠ 104 ∧ j ≠ 105 ∧ j ≠ 106 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; revert hn; decide)
    have hik : IncKeep j := ⟨hj, by revert hn; decide +revert, by revert hn; decide +revert,
      by revert hn; decide +revert, by revert hn; decide +revert, by revert hn; decide +revert,
      by revert hn; decide +revert⟩
    simp only [hs6, Op.apply, set_w, if_neg a.1, if_neg a.2.1]
    rw [hkeep5 j hik, w4 j a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2]
    exact fx j hj hn
  refine ⟨⟨KS.mk' P hk5 (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk5.bound))
      (by simp [hs6, Op.apply]) (fun j hj => ?_), by rw [e96]; omega, by rw [e94, e96], hW3,
      by simp [hs6, Op.apply, hstk5, hstk, hs4, hstk3, hstk2, hs1], by rw [hd6]; exact frame_trans' P hfr hfr5,
      fun v' l hv' hl => ?_, fun n hn => ?_⟩, by rw [e96]; omega⟩
  · have a : j ≠ 94 ∧ j ≠ 96 := ⟨by intro e; subst e; revert hj; decide,
      by intro e; subst e; revert hj; decide⟩
    simp [hs6, Op.apply, set_w, a.1, a.2]
  · rw [hd6, e96]
    by_cases hvv : v' = v
    · subst hvv
      have h1 := hinc l hl
      rw [h97 l hl] at h1
      have h2 := hhl v l hvm hl
      rw [if_neg (lt_irrefl _), add_zero] at h2
      rw [if_pos (Nat.lt_succ_self _)]
      exact h1.trans (Int.ModEq.add_right _ h2)
    · rw [hoth5 _ (fun l' _ e => hvv (by cases e; rfl))]
      have : (v' < v + 1) ↔ (v' < v) := by omega
      simp only [this]
      exact hhl v' l hv' hl
  · rw [hd6, hoth5 _ (fun l' hl' e => hn v l' hvm hl' e)]
    exact hoth n hn
theorem vecIII_rt (h : EHyp P) (ℓ i A : ℕ) (hV : VNode P ℓ i A) (pos : Bool) (idx : ℕ → ℕ)
    (st0 : St) (hk : KS P st0) (h78 : st0.w 78 = A) (h81 : st0.w 81 = P.C.md ℓ i)
    (h82 : st0.w 82 = P.C.ex ℓ i)
    (h83 : st0.w 83 = (P.C.pol ℓ i).toNat) (h103 : st0.w 103 = P.C.md ℓ i - 1)
    (hex : P.C.ex ℓ i < P.C.md ℓ i)
    (hidx : ∀ l, l < P.W → ((st0.w 90).testBit l).toNat + 2 * ((st0.w 91).testBit l).toNat = idx l) :
    RT P.x P.W P.S (vecIII pos) st0 (fun s =>
      (∀ v l, v < P.C.md ℓ i → l < P.W → P.dec s.dirty (.hv ℓ i v l) ≡
        P.dec st0.dirty (.hv ℓ i v l) + sg pos * ((m3 P ℓ i idx v l).toNat : ℤ) [ZMOD 2 ^ P.κ]) ∧
      (∀ n, (∀ v l, v < P.C.md ℓ i → l < P.W → n ≠ .hv ℓ i v l) →
        P.dec s.dirty n = P.dec st0.dirty n) ∧
      P.frame st0.dirty s.dirty ∧ KS P s ∧ (∀ j : Wd, j.val < 108 → ¬ W3 j → s.w j = st0.w j) ∧
      s.stk = st0.stk)
      (2 * opCost P.W P.S + 5 * (c3 P + ctlCost)) := by
  have hW1 := W_pos P h
  unfold vecIII
  refine RT.opB (by trivial) (RT.opB (by trivial) ?_ (by omega)) (by omega)
  set s1 := Op.apply P.x P.W (Op.apply P.x P.W st0 (.zero 96)) (.lt 94 96 81) with hs1
  have e96 : s1.w 96 = 0 := by simp [hs1, Op.apply, set_w]
  have hI1 : Inv3 P ℓ i pos idx st0 s1 := by
    refine ⟨KS.mk' P hk (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk.bound))
      (by simp [hs1, Op.apply]) (fun j hj => ?_), by omega, ?_, fun j hj hn => ?_,
      by simp [hs1, Op.apply], by simp only [hs1, Op.apply]; exact frame_refl' P _,
      fun v l _ _ => ?_, fun n _ => by simp [hs1, Op.apply]⟩
    · have a : j ≠ 94 ∧ j ≠ 96 := ⟨by intro e; subst e; revert hj; decide,
        by intro e; subst e; revert hj; decide⟩
      simp [hs1, Op.apply, set_w, a.1, a.2]
    · rw [e96]; simp [hs1, Op.apply, set_w, h81]
    · have a : j ≠ 94 ∧ j ≠ 96 := ⟨by intro e; subst e; revert hn; decide,
        by intro e; subst e; revert hn; decide⟩
      simp [hs1, Op.apply, set_w, a.1, a.2]
    · rw [e96]; simp [hs1, Op.apply]
  rw [seqs_one]
  refine RT.mono (RT.loop (Inv3 P ℓ i pos idx st0) (fun s => P.C.md ℓ i - s.w 96) _
    (fun s hI h94 => vecIII_body P h ℓ i A hV pos idx st0 h78 h81 h82 h83 h103 hex hidx s hI h94)
    s1 hI1) ?_ ?_
  · rintro s ⟨⟨hk', hv, h94', hkeep, hstk, hfr, hhl, hoth⟩, h94⟩
    have hvm : s.w 96 = P.C.md ℓ i := by
      by_contra hc
      rw [h94', if_pos (by omega)] at h94; simp at h94
    refine ⟨fun v l hv hl => ?_, hoth, hfr, hk', hkeep, hstk⟩
    have := hhl v l hv hl
    rwa [if_pos (by omega)] at this
  · rw [e96]; simp only [Nat.sub_zero]
    have := hV.md_le
    have : (P.C.md ℓ i + 1) * (c3 P + ctlCost) ≤ 5 * (c3 P + ctlCost) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem slot_eq (ℓ i t : ℕ) : P.lay.slot ℓ i t = P.lay.blk ℓ i + t * 2 ^ P.WB := rfl
theorem vreg (h : EHyp P) (ℓ i o : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) (ho : o = 0 ∨ (1 ≤ ℓ ∧ 1 ≤ o ∧ o - 1 < P.C.md ℓ i)) :
    PReg P (fun s => vecName ℓ i o s) (fun j => P.lay.blk ℓ i + (o * 2 ^ P.KB + j) * 2 ^ P.WB) where
  ad_lt j hj := by
    have := slot_lt P h ℓ i _ hℓ hi (slot_vec_o P ℓ i o j hv ho hj)
    rwa [slot_eq] at this
  read Dt hl j hj := by
    have := vec_read P h ℓ i o j hℓ hi hv ho hj Dt hl
    rwa [slot_eq] at this
  write Dt hl j hj u := by
    have := vec_write P h ℓ i o j hℓ hi hv ho hj Dt hl u
    simp only [slot_eq] at this
    exact this
  canon Dt s := by
    have := dec_canon P Dt (vecName ℓ i o s)
    have hm : (modOf P.C P.W P.κ (vecName ℓ i o s) : ℤ) = 2 ^ P.κ := by
      unfold vecName; split_ifs <;> simp [modOf, hv]
    rwa [hm] at this
theorem oreg (h : EHyp P) (ℓ i : ℕ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) :
    PReg P (fun s => .out ℓ i s) (fun j => P.lay.blk ℓ i + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) := by
  have := vreg P h ℓ i 0 hℓ hi hv (Or.inl rfl)
  simpa [vecName] using this
theorem hreg (h : EHyp P) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) (hvm : v < P.C.md ℓ i) :
    PReg P (fun s => .hv ℓ i v s)
      (fun j => P.lay.blk ℓ i + ((v + 1) * 2 ^ P.KB + j) * 2 ^ P.WB) := by
  have := vreg P h ℓ i (v + 1) hℓ hi hv (Or.inr ⟨h1, by omega, by omega⟩)
  simpa [vecName] using this
theorem vnode (h : EHyp P) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ)
    (hv : P.C.vec ℓ i = true) : VNode P ℓ i (P.lay.blk ℓ i) where
  md_pos := (h.wf ℓ h1 hℓ i hi).1
  md_le := h.vec_md ℓ i h1 hℓ hi hv
  md_dvd := h.md_dvdW ℓ i h1 hℓ hi
  hlp v hvm := hreg P h ℓ i v h1 hℓ hi hv hvm
  out := oreg P h ℓ i hℓ hi hv
  bnd := by
    have hb := blk_lt P h ℓ i hℓ hi
    obtain ⟨-, -, -, -, hκ, -⟩ := lay_bounds P h
    have : 2 ^ P.SB = 8 * 2 ^ P.KB * 2 ^ P.WB := by
      unfold EP.SB; rw [pow_add, pow_add]; ring
    have : (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ 8 * 2 ^ P.KB * 2 ^ P.WB :=
      Nat.mul_le_mul_right _ (by omega)
    omega
end E1
variable (P : EP)
theorem incOut_spec' (h : EHyp P) (pos : Bool) (i : ℕ) (hi : i < P.C.size 0)
    (hv : P.C.vec 0 i = true) :
    Spec P.x P.W P.S (incPlanes pos outPlaneAddr)
      (fun st => ECtx P st ∧ st.w 78 = P.lay.blk 0 i)
      (fun st st' => (∀ s, s < P.W → P.dec st'.dirty (.out 0 i s) ≡
          P.dec st.dirty (.out 0 i s) + sg pos * (((st.w 97).testBit s).toNat : ℤ)
            [ZMOD 2 ^ P.κ]) ∧
        (∀ n, (∀ s, s < P.W → n ≠ .out 0 i s) → P.dec st'.dirty n = P.dec st.dirty n) ∧
        P.frame st.dirty st'.dirty ∧ ECtx P st' ∧
        (∀ j : Wd, (j.val < 40 ∨ (64 ≤ j.val ∧ j.val < 93) ∨ j.val = 94 ∨ j.val = 96 ∨
          j.val = 99 ∨ (102 ≤ j.val ∧ j.val < 108)) → st'.w j = st.w j) ∧ st'.stk = st.stk)
      (fun _ => 100 * (P.κ + 1) * P.stepC) := by
  intro st ⟨hc, h78⟩
  have hk := E1.KS.of_ectx P hc
  have hR := E1.oreg P h 0 i (Nat.zero_le _) hi hv
  have hA : P.lay.blk 0 i + P.κ * 2 ^ P.WB ≤ P.len := by
    have hb := blk_lt P h 0 i (Nat.zero_le _) hi
    obtain ⟨-, -, -, -, hκ, -⟩ := lay_bounds P h
    have : 2 ^ P.SB = 8 * 2 ^ P.KB * 2 ^ P.WB := by
      unfold EP.SB; rw [pow_add, pow_add]; ring
    have : P.κ * 2 ^ P.WB ≤ 8 * 2 ^ P.KB * 2 ^ P.WB := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨st', c', hr, ⟨hinc, hoth, hfr, hk', hkeep, hstk⟩, hc'⟩ :=
    E1.incPlanes_rt P h pos outPlaneAddr _ _ hR _ st
      (E1.outPlaneAddr_ok P h st _ h78 hA) hk
  have hkw : ∀ j : Wd, (j.val < 40 ∨ (64 ≤ j.val ∧ j.val < 93) ∨ j.val = 94 ∨ j.val = 96 ∨
      j.val = 99 ∨ (102 ≤ j.val ∧ j.val < 108)) → st'.w j = st.w j := by
    intro j hj
    exact hkeep j (by simp only [E1.IncKeep]; omega)
  refine ⟨st', c', hr, ⟨hinc, hoth, hfr, E1.ectx_of P h hc
    (fun j hj => hkeep j (by simp only [E1.IncKeep]; omega))
    hk'.bound (by rw [hk'.dlen, hc.dlen]), hkw, hstk⟩, ?_⟩
  unfold EP.stepC
  generalize opCost P.W P.S = o at hc' ⊢
  generalize ctlCost = t at hc' ⊢
  have hk1 : 1 ≤ P.κ + 1 := by omega
  generalize P.κ + 1 = k at hc' hk1 ⊢
  nlinarith
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem RT.app {x : List Bool} {W S : ℕ} : ∀ {l1 l2 : List Prog}, l1 ≠ [] → l2 ≠ [] →
    ∀ {st : St} {Q1 Q : St → Prop} {c1 c2 : ℕ}, RT x W S (seqs l1) st Q1 c1 →
    (∀ s, Q1 s → RT x W S (seqs l2) s Q c2) → RT x W S (seqs (l1 ++ l2)) st Q (c1 + c2)
  | [], _, h1, _, _, _, _, _, _, _, _ => absurd rfl h1
  | [p], l2, _, h2, st, Q1, Q, c1, c2, hA, hB => by
    obtain ⟨b, r, rfl⟩ : ∃ b r, l2 = b :: r := by
      cases l2 with
      | nil => exact absurd rfl h2
      | cons b r => exact ⟨b, r, rfl⟩
    exact RT.seq hA hB
  | p :: q :: r, l2, _, h2, st, Q1, Q, c1, c2, hA, hB => by
    obtain ⟨s', c', hrun, hq, hc⟩ := hA
    cases hrun with
    | seq hr1 hr2 =>
      rename_i m c₁ c₂
      obtain ⟨s'', c'', hr', hq', hc'⟩ :=
        RT.app (l1 := q :: r) (by simp) h2 (st := m) (c1 := c₂) ⟨s', c₂, hr2, hq, le_rfl⟩ hB
      exact ⟨s'', c₁ + c'', Run.seq hr1 hr', hq', by omega⟩
theorem RT.appB {x : List Bool} {W S : ℕ} {l1 l2 : List Prog} (h1 : l1 ≠ []) (h2 : l2 ≠ [])
    {st : St} {Q1 Q : St → Prop} {c1 c : ℕ} (hA : RT x W S (seqs l1) st Q1 c1)
    (hB : ∀ s, Q1 s → RT x W S (seqs l2) s Q (c - c1)) (hc : c1 ≤ c) :
    RT x W S (seqs (l1 ++ l2)) st Q c :=
  RT.mono (RT.app h1 h2 hA hB) (fun _ h => h) (by omega)
theorem haddr_rt (h : EHyp P) (d a : Wd) (hd : d = 98 ∨ d = 100) (ha : a = 90 ∨ a = 100)
    (st : St) (hk : KS P st)
    (hHa : P.base + 4 * 2 ^ P.WB + (st.w a + st.w 104) * 2 ^ P.WB + P.W ≤ P.len) :
    RT P.x P.W P.S (seqs [.op (.add d a 104), shlV d d 64, .op (.add d d 20), .op (.add d d 69),
      .op (.add d d 69), .op (.add d d 69), .op (.add d d 69)]) st (fun s =>
      s.w d = P.base + 4 * 2 ^ P.WB + (st.w a + st.w 104) * 2 ^ P.WB ∧
      (∀ j : Wd, j ≠ d → j.val < 108 → s.w j = st.w j) ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧
      KS P s) (22 * opCost P.W P.S) := by
  have hW1 := W_pos P h
  have hlen := h.len_lt
  have hdn : d ≠ 104 ∧ d ≠ 20 ∧ d ≠ 69 ∧ d.val < 108 := by
    rcases hd with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hpow : 1 ≤ 2 ^ P.WB := Nat.one_le_two_pow
  set y := st.w a + st.w 104 with hy
  have hyle : y ≤ y * 2 ^ P.WB := Nat.le_mul_of_pos_right _ hpow
  refine RT.opB (by trivial) ?_ (by omega)
  set s1 := Op.apply P.x P.W st (.add d a 104) with hs1
  have w1 : ∀ j : Wd, j ≠ d → s1.w j = st.w j := by intro j hj; simp [hs1, Op.apply, set_w, hj]
  have hk1 : KS P s1 := KS.mk' P hk (apply_bnd hW1 _ rfl _ hk.bound) (by simp [hs1, Op.apply])
    (fun j hj => w1 j (by
      rcases hd with rfl | rfl <;> (intro e; subst e; revert hj; decide)))
  have e1 : s1.w d = y := by
    simp [hs1, Op.apply, set_w]; exact Nat.mod_eq_of_lt (by omega)
  refine RT.prgB (RT.of_spec (shlV_spec P.x P.W P.S d d 64 hdn.2.2.2 hdn.2.2.2 (by decide))
    (shl_pre P h hk1 64 (Or.inl rfl))) ?_ (by omega)
  rintro s2 ⟨h2, hw2, hd2, -, hstk2, hb2⟩
  rw [e1, hk1.w64, shl_eq (by omega)] at h2
  have h20 : s2.w 20 = P.base := by
    rw [hw2 20 (by intro e; exact hdn.2.1 e.symm) (by decide), w1 20 (by intro e; exact hdn.2.1 e.symm)]
    exact hk.w20
  have h69 : s2.w 69 = 2 ^ P.WB := by
    rw [hw2 69 (by intro e; exact hdn.2.2.1 e.symm) (by decide),
      w1 69 (by intro e; exact hdn.2.2.1 e.symm)]
    exact hk.w69
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opL (by trivial) ?_ (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have m1 : (y * 2 ^ P.WB + P.base) % 2 ^ P.W = y * 2 ^ P.WB + P.base := Nat.mod_eq_of_lt (by omega)
  have m2 : (y * 2 ^ P.WB + P.base + 2 ^ P.WB) % 2 ^ P.W = y * 2 ^ P.WB + P.base + 2 ^ P.WB :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : (y * 2 ^ P.WB + P.base + 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W =
      y * 2 ^ P.WB + P.base + 2 ^ P.WB + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  have m4 : (y * 2 ^ P.WB + P.base + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W =
      y * 2 ^ P.WB + P.base + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  have m5 : (y * 2 ^ P.WB + P.base + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W =
      y * 2 ^ P.WB + P.base + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB :=
    Nat.mod_eq_of_lt (by omega)
  have hb5 : ∀ i, (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
      (Op.apply P.x P.W s2 (.add d d 20)) (.add d d 69)) (.add d d 69)) (.add d d 69))
      (.add d d 69)).w i < 2 ^ P.W :=
    apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
      (apply_bnd hW1 _ rfl _ hb2))))
  have w5 : ∀ j : Wd, j ≠ d → j.val < 108 → (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
      (Op.apply P.x P.W (Op.apply P.x P.W s2 (.add d d 20)) (.add d d 69)) (.add d d 69))
      (.add d d 69)) (.add d d 69)).w j = st.w j := by
    intro j hj hj'
    simp only [Op.apply, set_w, if_neg hj]
    rw [hw2 j hj hj', w1 j hj]
  refine ⟨?_, w5, by simp [Op.apply, hd2, hs1], by simp [Op.apply, hstk2, hs1], ?_⟩
  · simp only [Op.apply, set_w, if_pos rfl, h2, h20, h69]
    have hd20 : d ≠ 20 := hdn.2.1
    have hd69 : d ≠ 69 := hdn.2.2.1
    simp only [if_neg hd20.symm, if_neg hd69.symm, h20, h69]
    simp only [if_true]
    rw [m1, m2, m3, m4, m5]; ring
  · exact KS.mk' P hk hb5 (by simp [Op.apply, hd2, hs1]) (fun j hj => w5 j (by
      rcases hd with rfl | rfl <;> (intro e; subst e; revert hj; decide)) (by revert hj; decide +revert))
def vIV (W : ℕ) (add : Bool) (o hh g : ℕ) : ℕ :=
  if add then (o + (hh + g) % 2 ^ W) % 2 ^ W else (o + (2 ^ W - (hh + g) % 2 ^ W)) % 2 ^ W
theorem cast_mod_cong (W a : ℕ) : (((a % 2 ^ W : ℕ)) : ℤ) ≡ (a : ℤ) [ZMOD 2 ^ W] := by
  rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
theorem vIV_cong (W : ℕ) (add : Bool) (o hh g : ℕ) :
    ((vIV W add o hh g : ℕ) : ℤ) ≡ o + sg add * ((hh : ℤ) + g) [ZMOD 2 ^ W] := by
  have hp : 0 < 2 ^ W := by positivity
  have hm : (hh + g) % 2 ^ W < 2 ^ W := Nat.mod_lt _ hp
  obtain ⟨k, hk⟩ := (cast_mod_cong W (hh + g)).dvd
  unfold vIV
  cases add
  · simp only [Bool.false_eq_true, if_false, sg]
    refine (cast_mod_cong _ _).trans (Int.modEq_iff_dvd.mpr ⟨-k - 1, ?_⟩)
    rw [Nat.cast_add, Nat.cast_sub hm.le]
    push_cast at hk ⊢
    linear_combination -hk
  · simp only [if_true, sg]
    refine (cast_mod_cong _ _).trans (Int.modEq_iff_dvd.mpr ⟨k, ?_⟩)
    push_cast at hk ⊢
    linear_combination hk
theorem itemIV_rt (h : EHyp P) (add : Bool) (st : St) (hk : KS P st) (B Ha : ℕ)
    (h78 : st.w 78 = B) (hHa : Ha = P.base + 4 * 2 ^ P.WB + (st.w 90 + st.w 104) * 2 ^ P.WB)
    (hHal : Ha + P.W ≤ P.len) (hB : B + 2 ^ P.WB + P.W ≤ P.len) :
    RT P.x P.W P.S (itemIV add) st (fun s =>
      s.dirty = wrBits st.dirty B P.W (vIV P.W add (rdBits st.dirty B P.W)
        (rdBits st.dirty Ha P.W) (rdBits st.dirty (B + 2 ^ P.WB) P.W)) ∧
      (∀ j : Wd, j ≠ 98 → j ≠ 99 → j ≠ 100 → j.val < 108 → s.w j = st.w j) ∧
      s.stk = st.stk ∧ KS P s) (40 * opCost P.W P.S) := by
  have hW1 := W_pos P h
  have hlen := h.len_lt
  unfold itemIV
  show RT _ _ _ (seqs ([.op (.add 98 90 104), shlV 98 98 64, .op (.add 98 98 20), .op (.add 98 98 69),
      .op (.add 98 98 69), .op (.add 98 98 69), .op (.add 98 98 69)] ++
      [.op (.setDA 98), .op (.loadD 99), .op (.add 98 78 69), .op (.setDA 98), .op (.loadD 100),
      .op (.add 99 99 100), .op (.setDA 78), .op (.loadD 100),
      .op (if add then .add 100 100 99 else .sub 100 100 99), .op (.storeD 100)])) _ _ _
  refine RT.appB (by simp) (by simp) (haddr_rt P h 98 90 (Or.inl rfl) (Or.inl rfl) st hk
    (by rw [← hHa]; exact hHal)) ?_ (by omega)
  rintro s1 ⟨h98, hw1, hd1, hstk1, hk1⟩
  rw [← hHa] at h98
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opB (by cases add <;> trivial) (RT.opL (by trivial) ?_ (by omega)) (by omega)) (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have h78' : s1.w 78 = B := by rw [hw1 78 (by decide) (by decide), h78]
  have h69 : s1.w 69 = 2 ^ P.WB := hk1.w69
  have hBm : (B + 2 ^ P.WB) % 2 ^ P.W = B + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases add <;>
    simp [Op.apply, set_w, h98, h78', h69, hBm, hd1, vIV]
  · intro j a b c d
    cases add <;> simp [Op.apply, set_w, a, b, c] <;> exact hw1 j a d
  · cases add <;> simp [Op.apply, hstk1]
  · refine KS.mk' P hk1 ?_ ?_ (fun j hj => ?_)
    · cases add <;>
      exact apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
        (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
        (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk1.bound)))))))))
    · cases add <;> simp [Op.apply, wrBits_length']
    · have a : j ≠ 98 ∧ j ≠ 99 ∧ j ≠ 100 := ⟨by intro e; subst e; revert hj; decide,
        by intro e; subst e; revert hj; decide, by intro e; subst e; revert hj; decide⟩
      cases add <;> simp [Op.apply, set_w, a.1, a.2.1, a.2.2]
theorem idx_mod (M md idx ex : ℕ) (hdvd : md ∣ M) (hex : ex ≤ md) (hM : ex ≤ M) :
    (idx + md + (M - ex)) % M % md = (idx + md - ex) % md := by
  rw [Nat.mod_mod_of_dvd _ hdvd,
    show idx + md + (M - ex) = (idx + md - ex) + M by omega]
  obtain ⟨c, rfl⟩ := hdvd
  exact Nat.add_mul_mod_self_left _ _ _
def vG (W : ℕ) (pos : Bool) (g p : ℕ) : ℕ :=
  if pos then (g + p) % 2 ^ W else (g + (2 ^ W - p)) % 2 ^ W
def vH (W : ℕ) (pos pol : Bool) (hv : ℕ) : ℕ :=
  if pol = pos then (hv + (2 ^ W - 1)) % 2 ^ W else (hv + 1) % 2 ^ W
theorem vG_cong (W : ℕ) (pos : Bool) (g : ℕ) (pol : Bool) (hW : 1 ≤ W) :
    ((vG W pos g pol.toNat : ℕ) : ℤ) ≡ g + sg pos * (pol.toNat : ℤ) [ZMOD 2 ^ W] := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hp : pol.toNat ≤ 2 ^ W := le_trans (Bool.toNat_le _) (by omega)
  unfold vG
  cases pos
  · simp only [Bool.false_eq_true, if_false, sg]
    refine (cast_mod_cong _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
    rw [Nat.cast_add, Nat.cast_sub hp]
    push_cast; ring
  · simp only [if_true, sg]
    refine (cast_mod_cong _ _).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
    push_cast; ring
theorem vH_cong (W : ℕ) (pos pol : Bool) (hv : ℕ) (hW : 1 ≤ W) :
    ((vH W pos pol hv : ℕ) : ℤ) ≡
      hv + sg pos * (((!pol).toNat : ℤ) - (pol.toNat : ℤ)) [ZMOD 2 ^ W] := by
  have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  unfold vH
  cases pos <;> cases pol <;> simp only [sg, Bool.false_eq_true, if_false, if_true,
    Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, decide_true, decide_false]
  all_goals first
    | (refine (cast_mod_cong _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
       rw [Nat.cast_add, Nat.cast_sub h1]; push_cast; ring)
    | (refine (cast_mod_cong _ _).trans (Int.modEq_iff_dvd.mpr ⟨0, ?_⟩)
       push_cast; ring)
theorem iteH_rt (pos : Bool) (s : St) :
    RT P.x P.W P.S (.ite 83 (.op (if pos then .dec 99 else .inc 99))
      (.op (if pos then .inc 99 else .dec 99))) s (fun s' =>
      s'.w 99 = (if (s.w 83 % 2 = 1 ↔ pos = true) then (s.w 99 + (2 ^ P.W - 1)) % 2 ^ P.W
        else (s.w 99 + 1) % 2 ^ P.W) ∧
      (∀ j : Wd, j ≠ 99 → s'.w j = s.w j) ∧ s'.dirty = s.dirty ∧ s'.da = s.da ∧
      s'.stk = s.stk) (opCost P.W P.S + ctlCost) := by
  rcases Nat.mod_two_eq_zero_or_one (s.w 83) with e | e
  · refine RT.iteF e (RT.op (by cases pos <;> trivial) ⟨?_, ?_, ?_, ?_, ?_⟩) <;>
      cases pos <;> simp [Op.apply, set_w, e] <;> intro j hj <;> simp [hj]
  · refine RT.iteT e (RT.op (by cases pos <;> trivial) ⟨?_, ?_, ?_, ?_, ?_⟩) <;>
      cases pos <;> simp [Op.apply, set_w, e] <;> intro j hj <;> simp [hj]
theorem itemIII_rt (h : EHyp P) (pos : Bool) (st : St) (hk : KS P st) (B idx md ex hp : ℕ)
    (pol : Bool) (h78 : st.w 78 = B) (h90 : st.w 90 = idx) (h81 : st.w 81 = md)
    (h82 : st.w 82 = ex) (h83 : st.w 83 = pol.toNat) (h103 : st.w 103 = md - 1)
    (h104 : st.w 104 = hp) (hdvd : md ∣ 2 ^ P.W) (hex : ex < md)
    (Ha : ℕ) (hHa : Ha = P.base + 4 * 2 ^ P.WB + ((idx + md - ex) % md + hp) * 2 ^ P.WB)
    (hHal : Ha + P.W ≤ P.len) (hB : B + 2 ^ P.WB + P.W ≤ P.len)
    (hdisj : Ha + P.W ≤ B + 2 ^ P.WB) :
    RT P.x P.W P.S (itemIII pos) st (fun s =>
      s.dirty = wrBits (wrBits st.dirty (B + 2 ^ P.WB) P.W
          (vG P.W pos (rdBits st.dirty (B + 2 ^ P.WB) P.W) pol.toNat)) Ha P.W
        (vH P.W pos pol (rdBits st.dirty Ha P.W)) ∧
      (∀ j : Wd, j ≠ 98 → j ≠ 99 → j ≠ 100 → j.val < 108 → s.w j = st.w j) ∧
      s.stk = st.stk ∧ KS P s) (50 * opCost P.W P.S) := by
  have hW1 := W_pos P h
  have hlen := h.len_lt
  have hmd : md ≤ 2 ^ P.W := Nat.le_of_dvd (by positivity) hdvd
  have hct : ctlCost ≤ opCost P.W P.S := by unfold opCost ctlCost; omega
  unfold itemIII
  show RT _ _ _ (seqs ([.op (.add 98 78 69), .op (.setDA 98), .op (.loadD 99),
      .op (if pos then .add 99 99 83 else .sub 99 99 83), .op (.storeD 99),
      .op (.add 100 90 81), .op (.sub 100 100 82), .op (.band 100 100 103)] ++
      ([.op (.add 100 100 104), shlV 100 100 64, .op (.add 100 100 20), .op (.add 100 100 69),
      .op (.add 100 100 69), .op (.add 100 100 69), .op (.add 100 100 69)] ++
      [.op (.setDA 100), .op (.loadD 99),
      .ite 83 (.op (if pos then .dec 99 else .inc 99)) (.op (if pos then .inc 99 else .dec 99)),
      .op (.storeD 99)]))) _ _ _
  have hBm : (B + 2 ^ P.WB) % 2 ^ P.W = B + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  set uG := vG P.W pos (rdBits st.dirty (B + 2 ^ P.WB) P.W) pol.toNat with huG
  set v := (idx + md - ex) % md with hv
  have hA : RT P.x P.W P.S (seqs [.op (.add 98 78 69), .op (.setDA 98), .op (.loadD 99),
      .op (if pos then .add 99 99 83 else .sub 99 99 83), .op (.storeD 99),
      .op (.add 100 90 81), .op (.sub 100 100 82), .op (.band 100 100 103)]) st (fun s =>
      s.dirty = wrBits st.dirty (B + 2 ^ P.WB) P.W uG ∧ s.w 100 = v ∧
      (∀ j : Wd, j ≠ 98 → j ≠ 99 → j ≠ 100 → s.w j = st.w j) ∧ s.stk = st.stk ∧ KS P s)
      (8 * opCost P.W P.S) := by
    refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
      (RT.opB (by cases pos <;> trivial) (RT.opB (by trivial) (RT.opB (by trivial)
      (RT.opB (by trivial) (RT.opL (by trivial) ?_ (by omega)) (by omega)) (by omega)) (by omega))
      (by omega)) (by omega)) (by omega)) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases pos <;> simp [Op.apply, set_w, h78, hk.w69, hBm, h83, huG, vG]
    · cases pos <;> simp [Op.apply, set_w, h90, h81, h82, h103] <;>
      rw [and_md _ _ _ hdvd, idx_mod _ _ _ _ hdvd hex.le (by omega)]
    · intro j a b c; cases pos <;> simp [Op.apply, set_w, a, b, c]
    · cases pos <;> simp [Op.apply]
    · refine KS.mk' P hk ?_ ?_ (fun j hj => ?_)
      · cases pos <;>
        exact apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
          (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
          (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hk.bound)))))))
      · cases pos <;> simp [Op.apply, wrBits_length']
      · have a : j ≠ 98 ∧ j ≠ 99 ∧ j ≠ 100 := ⟨by intro e; subst e; revert hj; decide,
          by intro e; subst e; revert hj; decide, by intro e; subst e; revert hj; decide⟩
        cases pos <;> simp [Op.apply, set_w, a.1, a.2.1, a.2.2]
  refine RT.appB (by simp) (by simp) hA ?_ (by omega)
  rintro s1 ⟨hd1, h100, hw1, hstk1, hk1⟩
  have h104' : s1.w 104 = hp := by rw [hw1 104 (by decide) (by decide) (by decide), h104]
  refine RT.appB (by simp) (by simp) (haddr_rt P h 100 100 (Or.inr rfl) (Or.inr rfl) s1 hk1
    (by rw [h100, h104', add_comm v hp]; rw [hHa, add_comm v hp] at hHal; exact hHal)) ?_ (by omega)
  rintro s2 ⟨h100b, hw2, hd2, hstk2, hk2⟩
  rw [h100, h104'] at h100b
  have hHa' : s2.w 100 = Ha := by rw [h100b, hHa]
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.prgB (iteH_rt P pos _) ?_ (by omega))
    (by omega)) (by omega)
  rintro s3 ⟨h99, hw3, hd3, hda3, hstk3⟩
  have w2' : ∀ j : Wd, j ≠ 99 → (Op.apply P.x P.W (Op.apply P.x P.W s2 (.setDA 100))
      (.loadD 99)).w j = s2.w j := by intro j hj; simp [Op.apply, set_w, hj]
  have hb2' : ∀ x, (Op.apply P.x P.W (Op.apply P.x P.W s2 (.setDA 100)) (.loadD 99)).w x <
      2 ^ P.W := apply_bnd hW1 (.loadD 99) rfl _ (apply_bnd hW1 (.setDA 100) rfl _ hk2.bound)
  have hrd : rdBits (wrBits st.dirty (B + 2 ^ P.WB) P.W uG) Ha P.W = rdBits st.dirty Ha P.W :=
    EVC.rdBits_congr _ _ _ _ (fun j hj => EVC.wrBits_getD_out _ _ _ _ _ (Or.inl (by omega)))
  have h83' : s2.w 83 = pol.toNat := by
    rw [hw2 83 (by decide) (by decide), hw1 83 (by decide) (by decide) (by decide), h83]
  refine RT.opL (by trivial) ⟨?_, ?_, ?_, ?_⟩ (by omega)
  · have e99 : s3.w 99 = vH P.W pos pol (rdBits st.dirty Ha P.W) := by
      rw [h99]
      simp only [Op.apply, set_w, if_pos rfl, set_dirty, set_da, hHa', hd2, hd1, hrd, h83']
      unfold vH
      cases pos <;> cases pol <;> simp
    simp only [Op.apply, e99, hd3, hda3]
    simp [Op.apply, hHa', hd2, hd1]
  · intro j a b c d
    show s3.w j = st.w j
    rw [hw3 j b, w2' j b, hw2 j c d, hw1 j a b c]
  · simp [Op.apply, hstk3, hstk2, hstk1]
  · have hb3 : ∀ x, s3.w x < 2 ^ P.W := by
      intro x
      by_cases e : x = 99
      · subst e; rw [h99]; split_ifs <;> exact Nat.mod_lt _ (by positivity)
      · rw [hw3 x e]; exact hb2' x
    refine KS.mk' P hk2 hb3 ?_ (fun j hj => ?_)
    · simp [Op.apply, wrBits_length', hd3]
    · show s3.w j = s2.w j
      have e : j ≠ 99 := by intro e; subst e; revert hj; decide
      rw [hw3 j e, w2' j e]
end E1
end EV
end CS494S
end


