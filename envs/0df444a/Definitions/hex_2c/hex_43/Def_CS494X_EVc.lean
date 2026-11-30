-- Prove2me | Definitions.hex_2c.hex_43.Def_CS494X_EVc
-- name    : CS494X_EVc
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:14:17.358302+00:00
-- url     : https://prove2.me/theorems/2c43fef7-0dbe-5a27-9a1e-fe4fde5aa68e
-- title:
--   Catalytic sorting machine library, part EVc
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
namespace DX
section Fw
variable {x : List Bool} {W S : ℕ}
def Fw (x : List Bool) (W S : ℕ) (p : Prog) (st : St) (Q : St → Prop) (c : ℕ) : Prop :=
  ∃ st' c', Run x W S p st st' c' ∧ Q st' ∧ c' ≤ c
theorem Fw.mono {p : Prog} {st : St} {Q Q' : St → Prop} {c c' : ℕ} (h : Fw x W S p st Q c)
    (hQ : ∀ s, Q s → Q' s) (hc : c ≤ c') : Fw x W S p st Q' c' := by
  obtain ⟨s, c1, hr, hq, hc1⟩ := h
  exact ⟨s, c1, hr, hQ s hq, hc1.trans hc⟩
theorem Fw.seq {p q : Prog} {st : St} {Q : St → Prop} {c1 c2 : ℕ}
    (h : Fw x W S p st (fun s => Fw x W S q s Q c2) c1) : Fw x W S (.seq p q) st Q (c1 + c2) := by
  obtain ⟨s1, a, hr, ⟨s2, b, hr2, hq, hb⟩, ha⟩ := h
  exact ⟨s2, a + b, Run.seq hr hr2, hq, by omega⟩
def NS : Op → Prop
  | .push _ => False
  | .pop _ => False
  | _ => True
theorem Fw.op (o : Op) (ho : NS o) {st : St} {Q : St → Prop} {c : ℕ}
    (hq : Q (o.apply x W st)) (hc : opCost W S ≤ c) : Fw x W S (.op o) st Q c := by
  refine ⟨_, _, Run.op ?_, hq, hc⟩
  cases o <;> simp_all [NS, Op.Valid]
theorem Fw.ite {k : Wd} {p q : Prog} {st : St} {Q : St → Prop} {c : ℕ}
    (h1 : st.w k % 2 = 1 → Fw x W S p st Q c) (h0 : st.w k % 2 = 0 → Fw x W S q st Q c) :
    Fw x W S (.ite k p q) st Q (c + ctlCost) := by
  rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
  · obtain ⟨s, a, hr, hq, ha⟩ := h0 hb
    exact ⟨s, a + ctlCost, Run.iteF hb hr, hq, by omega⟩
  · obtain ⟨s, a, hr, hq, ha⟩ := h1 hb
    exact ⟨s, a + ctlCost, Run.iteT hb hr, hq, by omega⟩
theorem Fw.spec {p : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (hs : Spec x W S p pre post cost) {st : St} (hp : pre st) {Q : St → Prop} {c : ℕ}
    (hq : ∀ s, post st s → Q s) (hc : cost st ≤ c) : Fw x W S p st Q c := by
  obtain ⟨s, a, hr, hpo, ha⟩ := hs st hp
  exact ⟨s, a, hr, hq s hpo, ha.trans hc⟩
theorem Fw.loop {k : Wd} {p : Prog} (I : St → Prop) (μ : St → ℕ) (cb : ℕ)
    (hb : ∀ s, I s → s.w k % 2 = 1 → Fw x W S p s (fun s' => I s' ∧ μ s' < μ s) cb) :
    ∀ st, I st → Fw x W S (.loop k p) st (fun s => I s ∧ s.w k % 2 = 0)
      ((μ st + 1) * (cb + ctlCost)) := by
  have H : ∀ n st, I st → μ st ≤ n → Fw x W S (.loop k p) st (fun s => I s ∧ s.w k % 2 = 0)
      ((μ st + 1) * (cb + ctlCost)) := by
    intro n
    induction n with
    | zero =>
      intro st hi hμ
      rcases Nat.mod_two_eq_zero_or_one (st.w k) with h0 | h1
      · exact ⟨st, ctlCost, Run.loopF h0, ⟨hi, h0⟩, by nlinarith⟩
      · obtain ⟨s1, c1, _, ⟨_, hlt⟩, _⟩ := hb st hi h1
        omega
    | succ n ih =>
      intro st hi hμ
      rcases Nat.mod_two_eq_zero_or_one (st.w k) with h0 | h1
      · exact ⟨st, ctlCost, Run.loopF h0, ⟨hi, h0⟩, by nlinarith⟩
      · obtain ⟨s1, c1, hr, ⟨hi1, hlt⟩, hc1⟩ := hb st hi h1
        obtain ⟨s2, c2, hr2, hp2, hc2⟩ := ih s1 hi1 (by omega)
        refine ⟨s2, c1 + c2 + ctlCost, Run.loopT h1 hr hr2, hp2, ?_⟩
        have : (μ s1 + 1) * (cb + ctlCost) ≤ μ st * (cb + ctlCost) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
  intro st hi
  exact H _ st hi le_rfl
theorem seqs_cons2 (p q : Prog) (ps : List Prog) :
    seqs (p :: q :: ps) = .seq p (seqs (q :: ps)) := rfl
theorem seqs_one (p : Prog) : seqs [p] = p := rfl
end Fw
@[simp] theorem set_w' (st : St) (d i : Wd) (v : ℕ) :
    (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem set_ia' (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem set_da' (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
@[simp] theorem set_dirty' (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem set_stk' (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
def popcntD (W n : ℕ) : ℕ := ∑ s ∈ Finset.range W, (n.testBit s).toNat
def bitsum (n : ℕ) (f : ℕ → Bool) : ℕ := ∑ s ∈ Finset.range n, (f s).toNat * 2 ^ s
theorem bitsum_succ (n : ℕ) (f : ℕ → Bool) :
    bitsum (n + 1) f = bitsum n f + (f n).toNat * 2 ^ n := by
  simp [bitsum, Finset.sum_range_succ]
theorem bitsum_lt (n : ℕ) (f : ℕ → Bool) : bitsum n f < 2 ^ n := by
  induction n with
  | zero => simp [bitsum]
  | succ n ih =>
    rw [bitsum_succ, pow_succ]
    have : (f n).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem bitsum_testBit (n : ℕ) (f : ℕ → Bool) (t : ℕ) :
    (bitsum n f).testBit t = (decide (t < n) && f t) := by
  induction n with
  | zero => simp [bitsum]
  | succ n ih =>
    rw [bitsum_succ, mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitsum_lt n f)]
    split_ifs with h
    · rw [ih]; simp [h, show t < n + 1 by omega]
    · rcases Nat.lt_or_ge t (n + 1) with h2 | h2
      · have : t = n := by omega
        subst this
        cases f t <;> simp
      · have h3 : t - n ≠ 0 := by omega
        cases hb : f n <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem eq_bitsum (n v : ℕ) (hv : v < 2 ^ n) : v = bitsum n (fun s => v.testBit s) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [bitsum_testBit]
  rcases Nat.lt_or_ge t n with h | h
  · simp [h]
  · simp [show ¬ t < n by omega,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) h))]
theorem popcnt_bitsum (W : ℕ) (f : ℕ → Bool) :
    popcntD W (bitsum W f) = ∑ s ∈ Finset.range W, (f s).toNat := by
  unfold popcntD
  apply Finset.sum_congr rfl
  intro s hs
  rw [bitsum_testBit]
  simp [Finset.mem_range.mp hs]
theorem sum_testBit (κ v : ℕ) (hv : v < 2 ^ κ) :
    ∑ j ∈ Finset.range κ, (v.testBit j).toNat * 2 ^ j = v := by
  have := eq_bitsum κ v hv
  unfold bitsum at this
  exact this.symm
theorem popcnt_le (W n : ℕ) : popcntD W n ≤ W := by
  unfold popcntD
  calc ∑ s ∈ Finset.range W, (n.testBit s).toNat ≤ ∑ _s ∈ Finset.range W, 1 :=
        Finset.sum_le_sum (fun s _ => Bool.toNat_le _)
    _ = W := by simp
theorem testBit_ones (W s : ℕ) : (2 ^ W - 1).testBit s = decide (s < W) := by
  rw [Nat.testBit_two_pow_sub_one]
theorem sub_mod_eq {a b W : ℕ} (ha : a < 2 ^ W) (hb : b ≤ a) :
    (a + (2 ^ W - b)) % 2 ^ W = a - b := by
  have : a + (2 ^ W - b) = (a - b) + 2 ^ W := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
end DX
end EV
end CS494S
namespace CS494S
namespace EV
namespace DX
section FwB
variable {x : List Bool} {W S : ℕ}
theorem Fw.seqB {p q : Prog} {st : St} {Q : St → Prop} {c : ℕ} (c1 : ℕ)
    (h : Fw x W S p st (fun s => Fw x W S q s Q (c - c1)) c1) (hc : c1 ≤ c) :
    Fw x W S (.seq p q) st Q c :=
  Fw.mono (Fw.seq h) (fun _ h => h) (by omega)
theorem Fw.opB (o : Op) (ho : NS o) {q : Prog} {st : St} {Q : St → Prop} {c : ℕ}
    (h : Fw x W S q (o.apply x W st) Q (c - opCost W S)) (hc : opCost W S ≤ c) :
    Fw x W S (.seq (.op o) q) st Q c :=
  Fw.seqB (opCost W S) (Fw.op o ho h le_rfl) hc
theorem Fw.opG (o : Op) (ho : NS o) {q : Prog} {st : St} {Q : St → Prop} {c : ℕ}
    (h : ∀ s', s' = o.apply x W st → Fw x W S q s' Q (c - opCost W S)) (hc : opCost W S ≤ c) :
    Fw x W S (.seq (.op o) q) st Q c :=
  Fw.opB o ho (h _ rfl) hc
theorem Fw.opL (o : Op) (ho : NS o) {st : St} {Q : St → Prop} {c : ℕ}
    (h : ∀ s', s' = o.apply x W st → Q s') (hc : opCost W S ≤ c) :
    Fw x W S (.op o) st Q c :=
  Fw.op o ho (h _ rfl) hc
theorem Fw.specB {p q : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (hs : Spec x W S p pre post cost) {st : St} (hp : pre st) {Q : St → Prop} {c : ℕ}
    (c1 : ℕ) (hc1 : cost st ≤ c1)
    (h : ∀ s, post st s → Fw x W S q s Q (c - c1)) (hc : c1 ≤ c) :
    Fw x W S (.seq p q) st Q c :=
  Fw.seqB c1 (Fw.spec hs hp h hc1) hc
end FwB
theorem shr_and_one (n t : ℕ) : (n >>> t) &&& 1 = (n.testBit t).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ t) with h | h
  · rw [h]
    have : n.testBit t = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
    simp [this]
  · rw [h]
    have : n.testBit t = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
    simp [this]
end DX
end EV
end CS494S
namespace CS494S
namespace EV
namespace DX
def dst : Op → Option Wd
  | .zero d | .inc d | .dec d | .add d _ _ | .sub d _ _ | .copy d _ | .shl d _ | .shr d _
  | .band d _ _ | .bor d _ _ | .bxor d _ _ | .lt d _ _ | .eqz d _ | .nez d _ | .getIA d
  | .getDA d | .readIn d | .readD d | .pop d | .loadIn d | .loadD d => some d
  | _ => none
def Gd : Op → Prop
  | .push _ | .pop _ | .writeD _ | .storeD _ | .getIA _ | .getDA _ => False
  | _ => True
theorem wne {i : Wd} {n : ℕ} (j : Wd) (hj : j.val = n) (h : i.val ≠ n) : i ≠ j := by
  intro e; subst e; exact h hj
section
variable {x : List Bool} {W : ℕ}
theorem gd_ns {o : Op} (h : Gd o) : NS o := by cases o <;> simp_all [Gd, NS]
theorem apply_w_ne (o : Op) (hg : Gd o) (st : St) (i : Wd) (hd : ∀ d, dst o = some d → i ≠ d) :
    (o.apply x W st).w i = st.w i := by
  cases o <;> simp_all [Gd, dst, Op.apply]
theorem apply_dirty (o : Op) (hg : Gd o) (st : St) : (o.apply x W st).dirty = st.dirty := by
  cases o <;> simp_all [Gd, Op.apply]
theorem apply_stk (o : Op) (hg : Gd o) (st : St) : (o.apply x W st).stk = st.stk := by
  cases o <;> simp_all [Gd, Op.apply]
theorem rdBits_lt (l : List Bool) (a K : ℕ) : rdBits l a K < 2 ^ K := by
  have := bitsum_lt K (fun j => l.getD (a + j) false)
  simpa [bitsum, rdBits] using this
theorem apply_bound (o : Op) (hg : Gd o) (hW : 1 ≤ W) (st : St) (hb : ∀ i, st.w i < 2 ^ W)
    (i : Wd) : (o.apply x W st).w i < 2 ^ W := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hp : 0 < 2 ^ W := by positivity
  cases o <;> simp only [Gd] at hg <;> simp only [Op.apply, set_w'] <;>
    (try split_ifs) <;>
    first
    | exact hb i
    | exact hb _
    | exact Nat.mod_lt _ hp
    | omega
    | exact lt_of_le_of_lt (Nat.div_le_self _ _) (hb _)
    | exact Nat.and_lt_two_pow _ (hb _)
    | exact Nat.or_lt_two_pow (hb _) (hb _)
    | exact Nat.xor_lt_two_pow (hb _) (hb _)
    | exact rdBits_lt _ _ _
end
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable (P : EP)
def Fr (M : Wd → Prop) (s s' : St) : Prop :=
  (∀ i : Wd, ¬ M i → s'.w i = s.w i) ∧ s'.dirty = s.dirty ∧ s'.stk = s.stk ∧
    ∀ i, s'.w i < 2 ^ P.W
variable {P}
theorem Fr.trans {M M' N : Wd → Prop} {a b c : St} (h1 : Fr P M a b) (h2 : Fr P M' b c)
    (hM : ∀ i, M i → N i) (hM' : ∀ i, M' i → N i) : Fr P N a c := by
  refine ⟨fun i hi => ?_, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2⟩
  rw [h2.1 i (fun hh => hi (hM' i hh)), h1.1 i (fun hh => hi (hM i hh))]
theorem Fr.refl (M : Wd → Prop) (a : St) (hb : ∀ i, a.w i < 2 ^ P.W) : Fr P M a a :=
  ⟨fun _ _ => rfl, rfl, rfl, hb⟩
abbrev CtxW (i : Wd) : Prop := i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 107
theorem ectx_keep (h : EHyp P) {s s' : St} (e : ECtx P s)
    (hk : ∀ i : Wd, CtxW i → s'.w i = s.w i) (hl : s'.dirty.length = s.dirty.length)
    (hb : ∀ i, s'.w i < 2 ^ P.W) : ECtx P s' := by
  refine ⟨h.inv_stable s s' (fun i hi => hk i (Or.inl hi)) hl e.inv, hb, hl.trans e.dlen,
    (hk 16 (by decide)).trans e.w16, (hk 17 (by decide)).trans e.w17,
    (hk 18 (by decide)).trans e.w18, (hk 19 (by decide)).trans e.w19,
    (hk 20 (by decide)).trans e.w20, (hk 64 (by decide)).trans e.w64,
    (hk 65 (by decide)).trans e.w65, (hk 66 (by decide)).trans e.w66,
    (hk 67 (by decide)).trans e.w67, (hk 68 (by decide)).trans e.w68,
    (hk 69 (by decide)).trans e.w69, (hk 107 (by decide)).trans e.w107⟩
theorem ectx_fr (h : EHyp P) {M : Wd → Prop} (hM : ∀ i, M i → ¬ CtxW i) {s s' : St}
    (e : ECtx P s) (f : Fr P M s s') : ECtx P s' :=
  ectx_keep h e (fun i hi => f.1 i (fun hh => hM i hh hi)) (by rw [f.2.1]) f.2.2.2
theorem ectx_set (h : EHyp P) {s : St} (e : ECtx P s) (d : Wd) (hd : ¬ CtxW d) (v : ℕ)
    (hv : v < 2 ^ P.W) : ECtx P (s.set d v) := by
  refine ectx_keep h e (fun i hi => ?_) rfl (fun i => ?_)
  · have : i ≠ d := fun e' => hd (e' ▸ hi)
    simp [this]
  · by_cases hi : i = d
    · simp [hi, hv]
    · simp [hi, e.bound i]
theorem blk_eq (ℓ i : ℕ) : P.lay.blk ℓ i = P.R0 + (ℓ * 2 ^ P.LS + i) * 2 ^ P.SB := rfl
theorem slot_eq (ℓ i t : ℕ) : P.lay.slot ℓ i t = P.lay.blk ℓ i + t * 2 ^ P.WB := rfl
theorem toRegs_out (C : VC) (μ : MRegs) (ℓ i s : ℕ) : toRegs C μ (.out ℓ i s) = μ (.out ℓ i s) :=
  rfl
structure DFacts (P : EP) : Prop where
  shrV : ∀ d a k : Wd, d.val < 108 → a.val < 108 → k.val < 108 →
    Spec P.x P.W P.S (shrV d a k)
      (fun st => (∀ i, st.w i < 2 ^ P.W) ∧ st.w 20 + st.w k + P.W ≤ st.dirty.length ∧
        st.dirty.length < 2 ^ P.W)
      (fun st st' => st'.w d = st.w a >>> st.w k ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ P.W)
      (fun _ => 16 * opCost P.W P.S)
  shlV : ∀ d a k : Wd, d.val < 108 → a.val < 108 → k.val < 108 →
    Spec P.x P.W P.S (shlV d a k)
      (fun st => (∀ i, st.w i < 2 ^ P.W) ∧ st.w 20 + st.w k + P.W ≤ st.dirty.length ∧
        st.dirty.length < 2 ^ P.W)
      (fun st st' => st'.w d = (st.w a <<< st.w k) % 2 ^ P.W ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ P.W)
      (fun _ => 16 * opCost P.W P.S)
  popc : ∀ d a : Wd, d.val < 108 → ¬ (48 ≤ d.val ∧ d.val < 57) → a.val < 108 →
    ¬ (48 ≤ a.val ∧ a.val < 57) →
    Spec P.x P.W P.S (popc d a)
      (fun st => (∀ i, st.w i < 2 ^ P.W) ∧ st.w 64 = Nat.clog 2 P.W ∧ 1 ≤ P.W ∧
        st.w 20 + 3 * P.W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ P.W)
      (fun st st' => st'.w d = popcntD P.W (st.w a) ∧
        (∀ i : Wd, i ≠ d → ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val) → st'.w i = st.w i) ∧
        st'.dirty = st.dirty ∧ st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ P.W)
      (fun _ => 100 * (Nat.log 2 P.W + 2) ^ 2 * (opCost P.W P.S + ctlCost))
  blkAddr : ∀ d lw iw : Wd, d.val < 108 → lw.val < 108 → iw.val < 108 → d ≠ iw →
    Spec P.x P.W P.S (blkAddr d lw iw)
      (fun st => (∀ i, st.w i < 2 ^ P.W) ∧ st.w 20 + st.w 17 + P.W ≤ st.dirty.length ∧
        st.w 20 + st.w 66 + P.W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ P.W ∧
        st.w 67 + (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 < 2 ^ P.W)
      (fun st st' => st'.w d = st.w 67 + (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ P.W)
      (fun _ => 40 * opCost P.W P.S)
  bcast : ∀ d b : Wd,
    Spec P.x P.W P.S (bcast d b)
      (fun st => (∀ i, st.w i < 2 ^ P.W) ∧ st.w b ≤ 1)
      (fun st st' => st'.w d = (if st.w b = 1 then 2 ^ P.W - 1 else 0) ∧
        (∀ i : Wd, i ≠ d → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧ st'.da = st.da ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ P.W)
      (fun _ => 2 * opCost P.W P.S)
  lay : 1 ≤ P.W ∧ P.WB < P.W ∧ P.base + 3 * P.W ≤ P.len ∧ P.LS < P.W ∧ P.SB < P.W ∧
    P.base + P.LS + P.W ≤ P.len ∧ P.base + P.SB + P.W ≤ P.len ∧ P.κ ≤ 2 ^ P.KB
  blk : ∀ ℓ i, ℓ ≤ P.C.depth → i < P.C.size ℓ → P.lay.blk ℓ i + 2 ^ P.SB ≤ P.len
  plane : ∀ Dt : List Bool, Dt.length = P.len → ∀ ℓ j p, ℓ ≤ P.C.depth → j < P.C.size ℓ →
    P.C.vec ℓ j = true → p < P.κ →
    rdBits Dt (P.lay.blk ℓ j + p * 2 ^ P.WB) P.W =
      bitsum P.W (fun s => (P.dec Dt (.out ℓ j s)).toNat.testBit p)
  item : ∀ Dt : List Bool, Dt.length = P.len → ∀ ℓ j, ℓ ≤ P.C.depth → j < P.C.size ℓ →
    P.C.vec ℓ j = false → rdBits Dt (P.lay.blk ℓ j) P.W = (P.dec Dt (.out ℓ j 0)).toNat
  decv : ∀ (Dt : List Bool) ℓ j s, P.C.vec ℓ j = true →
    0 ≤ P.dec Dt (.out ℓ j s) ∧ P.dec Dt (.out ℓ j s) < 2 ^ P.κ
  deci : ∀ (Dt : List Bool) ℓ j s, P.C.vec ℓ j = false →
    0 ≤ P.dec Dt (.out ℓ j s) ∧ P.dec Dt (.out ℓ j s) < 2 ^ P.W
theorem sum_planes (κ W : ℕ) (val : ℕ → ℕ) (hv : ∀ s, s < W → val s < 2 ^ κ) :
    ∑ j ∈ Finset.range κ, 2 ^ j * popcntD W (bitsum W (fun s => (val s).testBit j)) =
      ∑ s ∈ Finset.range W, val s := by
  simp only [popcnt_bitsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← sum_testBit κ (val s) (hv s (Finset.mem_range.mp hs))]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_testBit κ (val s) (hv s (Finset.mem_range.mp hs))]
  ring
theorem lane_planes (κ W : ℕ) (val : ℕ → ℕ) (t : ℕ) (ht : t < W) (hv : val t < 2 ^ κ) :
    ∑ j ∈ Finset.range κ, 2 ^ j * ((bitsum W (fun s => (val s).testBit j)).testBit t).toNat =
      val t := by
  conv_rhs => rw [← sum_testBit κ (val t) hv]
  apply Finset.sum_congr rfl
  intro j _
  rw [bitsum_testBit]
  simp [ht, mul_comm]
theorem fr_op (o : Op) (hg : Gd o) (hW : 1 ≤ P.W) {M : Wd → Prop}
    (hM : ∀ d, dst o = some d → M d) (s : St) (hb : ∀ i, s.w i < 2 ^ P.W) :
    Fr P M s (o.apply P.x P.W s) :=
  ⟨fun i hi => apply_w_ne o hg s i (fun d hd e' => hi (e' ▸ hM d hd)), apply_dirty o hg s,
    apply_stk o hg s, apply_bound o hg hW s hb⟩
theorem fr_opv (o : Op) (hg : Gd o) (hW : 1 ≤ P.W) {M : Wd → Prop}
    (hM : ∀ d, dst o = some d → M d) {s s' : St} (hs' : s' = o.apply P.x P.W s)
    (hb : ∀ i, s.w i < 2 ^ P.W) : Fr P M s s' := hs' ▸ fr_op o hg hW hM s hb
theorem ectx_op (h : EHyp P) (o : Op) (hg : Gd o) (hW : 1 ≤ P.W)
    (hd : ∀ d, dst o = some d → ¬ CtxW d) {s : St} (e : ECtx P s) :
    ECtx P (o.apply P.x P.W s) :=
  ectx_fr h (M := fun d => ¬ CtxW d) (fun _ hi => hi) e (fr_op o hg hW hd s e.bound)
theorem Fr.mono {M N : Wd → Prop} {a b : St} (h : Fr P M a b) (hM : ∀ i, M i → N i) :
    Fr P N a b :=
  ⟨fun i hi => h.1 i (fun hh => hi (hM i hh)), h.2.1, h.2.2.1, h.2.2.2⟩
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
abbrev HornW (i : Wd) : Prop :=
  i.val = 90 ∨ i.val = 94 ∨ i.val = 95 ∨ i.val = 98 ∨ i.val = 99 ∨ i.val = 101 ∨ 108 ≤ i.val
def hsum (f : ℕ → ℕ) (κ m : ℕ) : ℕ := ∑ j ∈ Finset.range (κ - m), 2 ^ j * f (m + j)
theorem hsum_step (f : ℕ → ℕ) (κ m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ κ) :
    hsum f κ (m - 1) = f (m - 1) + 2 * hsum f κ m := by
  unfold hsum
  rw [show κ - (m - 1) = (κ - m) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show m - 1 + (j + 1) = m + j by omega, pow_succ]
  ring
theorem hsum_kappa (f : ℕ → ℕ) (κ : ℕ) : hsum f κ κ = 0 := by simp [hsum]
theorem hsum_zero (f : ℕ → ℕ) (κ : ℕ) :
    hsum f κ 0 = ∑ j ∈ Finset.range κ, 2 ^ j * f j := by simp [hsum]
theorem mod_dbl (a y N : ℕ) : ((a % N + a % N) % N + y) % N = (y + 2 * a) % N := by
  rw [← Nat.add_mod, Nat.mod_add_mod, ← two_mul, add_comm]
theorem horner_fw (h : EHyp P) (F : DFacts P) (body : Prog) (Mb : Wd → Prop)
    (hMb : ∀ i, Mb i → ¬ CtxW i ∧ i.val ≠ 90 ∧ i.val ≠ 95 ∧ i.val ≠ 98 ∧ i.val ≠ 101)
    (f : ℕ → ℕ) (cb : ℕ)
    (s : St)
    (hbody : ∀ s', ECtx P s' → Fr P (fun i => Mb i ∨ HornW i) s s' → Fw P.x P.W P.S body s'
      (fun s'' => s''.w 100 = f (s'.w 99) ∧ Fr P Mb s' s'') cb)
    (e : ECtx P s) (B : ℕ) (hB : s.w 89 = B) (hBl : B + P.κ * 2 ^ P.WB < 2 ^ P.W) :
    Fw P.x P.W P.S (horner body) s
      (fun s' => s'.w 90 = (s.w 90 + ∑ j ∈ Finset.range P.κ,
          2 ^ j * f (rdBits s.dirty (B + j * 2 ^ P.WB) P.W)) % 2 ^ P.W ∧
        Fr P (fun i => Mb i ∨ HornW i) s s' ∧ ECtx P s')
      (30 * opCost P.W P.S + (P.κ + 1) * (cb + 10 * opCost P.W P.S + ctlCost)) := by
  obtain ⟨hW1, hWBW, hb3, -, -, -, -, -⟩ := F.lay
  have hlen := h.len_lt
  have hκW := h.κ_le.2
  have hκ1 := h.κ_le.1
  have hHM : ∀ i, (Mb i ∨ HornW i) → ¬ CtxW i := by
    intro i hi
    rcases hi with hi | hi
    · exact (hMb i hi).1
    · simp only [CtxW]; omega
  set M : Wd → Prop := fun i => Mb i ∨ HornW i with hM
  set fp : ℕ → ℕ := fun j => f (rdBits s.dirty (B + j * 2 ^ P.WB) P.W) with hfp
  have hpW : 0 < 2 ^ P.W := by positivity
  rw [horner]
  simp only [seqs_cons2, seqs_one]
  refine Fw.opG (.zero 101) trivial (fun s1 hs1 => ?_) (by unfold opCost; omega)
  have f1 : Fr P M s s1 := hs1 ▸ fr_op (.zero 101) trivial hW1
    (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) s e.bound
  refine Fw.opG (.copy 95 19) trivial (fun s2 hs2 => ?_) (by unfold opCost; omega)
  have f2 : Fr P M s s2 := f1.trans (hs2 ▸ fr_op (.copy 95 19) trivial hW1
    (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) s1 f1.2.2.2)
    (fun _ h => h) (fun _ h => h)
  have e2 : ECtx P s2 := ectx_fr h hHM e f2
  have a2 : s2.w 95 = P.κ := by rw [hs2, hs1]; simp [Op.apply, e.w19]
  have a2' : s2.w 101 = 0 := by rw [hs2, hs1]; simp [Op.apply]
  have a2b : s2.w 89 = B := by rw [hs2, hs1]; simp [Op.apply, hB]
  have a2c : s2.w 90 = s.w 90 := by rw [hs2, hs1]; simp [Op.apply]
  refine Fw.specB (F.shlV 98 19 64 (by decide) (by decide) (by decide)) ?_
    (16 * opCost P.W P.S) le_rfl ?_ (by unfold opCost; omega)
  · refine ⟨e2.bound, ?_, ?_⟩ <;> rw [e2.dlen]
    · rw [e2.w20, e2.w64]; omega
    · exact hlen
  rintro s3 ⟨h98, hk3, hd3, -, hs3, hb3'⟩
  have f3 : Fr P M s s3 := f2.trans (M' := fun i : Wd => i.val = 98 ∨ 108 ≤ i.val)
    ⟨fun i hi => hk3 i (wne 98 rfl (by omega)) (by omega), hd3, hs3, hb3'⟩
    (fun _ h => h) (fun i hi => Or.inr (by simp only [HornW]; omega))
  have a3 : s3.w 98 = P.κ * 2 ^ P.WB := by
    rw [h98, e2.w19, e2.w64, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have a3' : s3.w 95 = P.κ := by rw [hk3 95 (by decide) (by decide), a2]
  have a3'' : s3.w 101 = 0 := by rw [hk3 101 (by decide) (by decide), a2']
  have a3b : s3.w 89 = B := by rw [hk3 89 (by decide) (by decide), a2b]
  have a3c : s3.w 90 = s.w 90 := by rw [hk3 90 (by decide) (by decide), a2c]
  refine Fw.opG (.add 98 98 89) trivial (fun s4 hs4 => ?_) (by unfold opCost; omega)
  refine Fw.opG (.nez 94 95) trivial (fun s5 hs5 => ?_) (by unfold opCost; omega)
  have f5 : Fr P M s s5 := by
    refine f3.trans (M' := fun i : Wd => i.val = 98 ∨ i.val = 94) ?_ (fun _ h => h)
      (fun i hi => Or.inr (by simp only [HornW]; omega))
    rw [hs5, hs4]
    exact (fr_op (.add 98 98 89) trivial hW1 (M := fun i : Wd => i.val = 98 ∨ i.val = 94)
      (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; simp) s3 hb3').trans
      (fr_op (.nez 94 95) trivial hW1 (M := fun i : Wd => i.val = 98 ∨ i.val = 94)
      (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; simp) _
      (apply_bound (.add 98 98 89) trivial hW1 s3 hb3')) (fun _ h => h) (fun _ h => h)
  have a5 : s5.w 98 = B + P.κ * 2 ^ P.WB := by
    rw [hs5, hs4]; simp [Op.apply, a3, a3b]; rw [Nat.mod_eq_of_lt (by omega)]; ring
  have a5' : s5.w 95 = P.κ := by rw [hs5, hs4]; simp [Op.apply, a3']
  have a5'' : s5.w 101 = 0 := by rw [hs5, hs4]; simp [Op.apply, a3'']
  have a5c : s5.w 90 = s.w 90 := by rw [hs5, hs4]; simp [Op.apply, a3c]
  have a5d : s5.w 94 = 1 := by rw [hs5, hs4]; simp [Op.apply, a3']; omega
  let I : St → Prop := fun t => ECtx P t ∧ Fr P M s t ∧ t.w 90 = s.w 90 ∧
    t.w 98 = B + t.w 95 * 2 ^ P.WB ∧ t.w 95 ≤ P.κ ∧ t.w 101 = hsum fp P.κ (t.w 95) % 2 ^ P.W ∧
    t.w 94 = (if t.w 95 = 0 then 0 else 1)
  have hI5 : I s5 := ⟨ectx_fr h hHM e f5, f5, a5c, by rw [a5, a5'], by omega,
    by rw [a5'', a5', hsum_kappa]; simp, by rw [a5d, a5']; simp; omega⟩
  have hbodyL : ∀ t, I t → t.w 94 % 2 = 1 → Fw P.x P.W P.S
      (seqs [.op (.dec 95), .op (.sub 98 98 69), .op (.setDA 98), .op (.loadD 99), body,
        .op (.add 101 101 101), .op (.add 101 101 100), .op (.nez 94 95)]) t
      (fun t' => I t' ∧ t'.w 95 < t.w 95) (cb + 7 * opCost P.W P.S) := by
    rintro t ⟨et, ft, t90, t98, t95, t101, t94⟩ hodd
    have hm1 : 1 ≤ t.w 95 := by
      by_contra hc; rw [if_pos (by omega)] at t94; omega
    simp only [seqs_cons2, seqs_one]
    refine Fw.opG (.dec 95) trivial (fun u1 hu1 => ?_) (by omega)
    refine Fw.opG (.sub 98 98 69) trivial (fun u2 hu2 => ?_) (by omega)
    refine Fw.opG (.setDA 98) trivial (fun u3 hu3 => ?_) (by omega)
    refine Fw.opG (.loadD 99) trivial (fun u4 hu4 => ?_) (by omega)
    have hX : 2 ^ P.WB ≤ t.w 98 := by
      rw [t98]; have := Nat.le_mul_of_pos_left (2 ^ P.WB) hm1; omega
    have b95 : u4.w 95 = t.w 95 - 1 := by
      rw [hu4, hu3, hu2, hu1]; simp [Op.apply]; exact sub_mod_eq (et.bound 95) hm1
    have b98 : u4.w 98 = B + (t.w 95 - 1) * 2 ^ P.WB := by
      rw [hu4, hu3, hu2, hu1]; simp [Op.apply]
      rw [et.w69, sub_mod_eq (et.bound 98) hX, t98, Nat.sub_one_mul]
      have : 2 ^ P.WB ≤ t.w 95 * 2 ^ P.WB := Nat.le_mul_of_pos_left _ hm1
      omega
    have b99 : u4.w 99 = rdBits s.dirty (B + (t.w 95 - 1) * 2 ^ P.WB) P.W := by
      rw [hu4, hu3, hu2, hu1]; simp [Op.apply]
      rw [et.w69, sub_mod_eq (et.bound 98) hX, ft.2.1, t98, Nat.sub_one_mul]
      have : 2 ^ P.WB ≤ t.w 95 * 2 ^ P.WB := Nat.le_mul_of_pos_left _ hm1
      congr 1; omega
    have b101 : u4.w 101 = t.w 101 := by rw [hu4, hu3, hu2, hu1]; simp [Op.apply]
    have b90 : u4.w 90 = t.w 90 := by rw [hu4, hu3, hu2, hu1]; simp [Op.apply]
    have fu : Fr P M t u4 := by
      have g1 : Fr P M t u1 := fr_opv (.dec 95) trivial hW1
        (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu1 et.bound
      have g2 : Fr P M u1 u2 := fr_opv (.sub 98 98 69) trivial hW1
        (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu2 g1.2.2.2
      have g3 : Fr P M u2 u3 := fr_opv (.setDA 98) trivial hW1
        (by intro d hd; simp only [dst, reduceCtorEq] at hd) hu3 g2.2.2.2
      have g4 : Fr P M u3 u4 := fr_opv (.loadD 99) trivial hW1
        (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu4 g3.2.2.2
      exact ((g1.trans g2 (fun _ h => h) (fun _ h => h)).trans g3 (fun _ h => h)
        (fun _ h => h)).trans g4 (fun _ h => h) (fun _ h => h)
    have eu : ECtx P u4 := ectx_fr h hHM et fu
    refine Fw.seqB cb (Fw.mono (hbody u4 eu (ft.trans fu (fun _ h => h) (fun _ h => h))) ?_ le_rfl)
      (by omega)
    rintro u5 ⟨c100, fb⟩
    have hnb : ∀ i : Wd, (i.val = 90 ∨ i.val = 95 ∨ i.val = 98 ∨ i.val = 101) → ¬ Mb i := by
      intro i hi hh; have := hMb i hh; omega
    have c101 : u5.w 101 = t.w 101 := by rw [fb.1 101 (hnb 101 (by decide)), b101]
    have c95 : u5.w 95 = t.w 95 - 1 := by rw [fb.1 95 (hnb 95 (by decide)), b95]
    have c98 : u5.w 98 = B + (t.w 95 - 1) * 2 ^ P.WB := by rw [fb.1 98 (hnb 98 (by decide)), b98]
    have c90 : u5.w 90 = s.w 90 := by rw [fb.1 90 (hnb 90 (by decide)), b90, t90]
    refine Fw.opG (.add 101 101 101) trivial (fun u6 hu6 => ?_) (by omega)
    refine Fw.opG (.add 101 101 100) trivial (fun u7 hu7 => ?_) (by omega)
    refine Fw.opL (.nez 94 95) trivial (fun u8 hu8 => ?_) (by omega)
    have fz : Fr P M s u8 := by
      have g1 : Fr P M u5 u6 := fr_opv (.add 101 101 101) trivial hW1
        (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu6 fb.2.2.2
      have g2 : Fr P M u6 u7 := fr_opv (.add 101 101 100) trivial hW1
        (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu7 g1.2.2.2
      have g3 : Fr P M u7 u8 := fr_opv (.nez 94 95) trivial hW1
        (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu8 g2.2.2.2
      exact (((ft.trans fu (fun _ h => h) (fun _ h => h)).trans fb (fun _ h => h)
        (fun _ h => Or.inl h)).trans g1 (fun _ h => h) (fun _ h => h)).trans
        (g2.trans g3 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have d95 : u8.w 95 = t.w 95 - 1 := by rw [hu8, hu7, hu6]; simp [Op.apply, c95]
    refine ⟨⟨ectx_fr h hHM e fz, fz, ?_, ?_, by omega, ?_, ?_⟩, by omega⟩
    · rw [hu8, hu7, hu6]; simp [Op.apply, c90]
    · rw [d95, hu8, hu7, hu6]; simp [Op.apply, c98]
    · rw [d95, hu8, hu7, hu6]; simp [Op.apply, c101, c100, b99, t101]
      rw [hsum_step fp P.κ (t.w 95) hm1 t95]; congr 1; simp only [hfp]; ring
    · rw [d95, hu8, hu7, hu6]; simp [Op.apply, c95]
  have hcb : (P.κ + 1) * (cb + 7 * opCost P.W P.S + ctlCost) ≤
      (P.κ + 1) * (cb + 10 * opCost P.W P.S + ctlCost) := Nat.mul_le_mul_left _ (by omega)
  refine Fw.seqB ((P.κ + 1) * (cb + 7 * opCost P.W P.S + ctlCost))
    (Fw.mono (Fw.loop I (fun t => t.w 95) (cb + 7 * opCost P.W P.S) hbodyL s5 hI5) ?_
      (by rw [a5'])) (by unfold opCost at *; omega)
  rintro t ⟨⟨et, ft, t90, t98, t95, t101, t94⟩, heven⟩
  have h0 : t.w 95 = 0 := by
    by_contra hc; rw [if_neg hc] at t94; omega
  refine Fw.opL (.add 90 90 101) trivial (fun u hu => ?_) (by unfold opCost at *; omega)
  have fu : Fr P M t u := fr_opv (.add 90 90 101) trivial hW1
    (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; right; decide) hu et.bound
  have fz : Fr P M s u := ft.trans fu (fun _ h => h) (fun _ h => h)
  refine ⟨?_, fz, ectx_fr h hHM e fz⟩
  rw [hu]; simp [Op.apply, t90, t101, h0, hsum_zero]; rfl
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
abbrev EdgeW (i : Wd) : Prop :=
  (48 ≤ i.val ∧ i.val < 57) ∨ i.val = 90 ∨ i.val = 91 ∨ (94 ≤ i.val ∧ i.val ≤ 102) ∨
    108 ≤ i.val
abbrev PopW (i : Wd) : Prop := (48 ≤ i.val ∧ i.val < 57) ∨ i.val = 100 ∨ 108 ≤ i.val
abbrev LaneW (i : Wd) : Prop := i.val = 100 ∨ 108 ≤ i.val
def popCost (P : EP) : ℕ := 100 * (Nat.log 2 P.W + 2) ^ 2 * (opCost P.W P.S + ctlCost)
def edgeK (P : EP) : ℕ := 100 * P.stepC + (P.κ + 1) * (popCost P + 20 * P.stepC)
theorem popCost_ge (P : EP) : 400 * opCost P.W P.S ≤ popCost P := by
  unfold popCost
  have : 4 ≤ (Nat.log 2 P.W + 2) ^ 2 := by
    have := Nat.pow_le_pow_left (by omega : 2 ≤ Nat.log 2 P.W + 2) 2
    simpa using this
  have h2 : opCost P.W P.S ≤ opCost P.W P.S + ctlCost := Nat.le_add_right _ _
  calc 400 * opCost P.W P.S ≤ 100 * 4 * (opCost P.W P.S + ctlCost) := by omega
    _ ≤ 100 * (Nat.log 2 P.W + 2) ^ 2 * (opCost P.W P.S + ctlCost) := by
      apply Nat.mul_le_mul_right; omega
theorem popc_body (h : EHyp P) (F : DFacts P) (s : St) (e : ECtx P s) :
    Fw P.x P.W P.S (popc 100 99) s
      (fun s' => s'.w 100 = popcntD P.W (s.w 99) ∧ Fr P PopW s s') (popCost P) := by
  obtain ⟨hW1, -, hb3, -⟩ := F.lay
  refine Fw.spec (F.popc 100 99 (by decide) (by decide) (by decide) (by decide))
    ⟨e.bound, by rw [e.w64]; rfl, hW1, by rw [e.w20, e.dlen]; omega,
      by rw [e.dlen]; exact h.len_lt⟩ ?_ le_rfl
  rintro s' ⟨h100, hk, hd, -, hs, hb⟩
  exact ⟨h100, ⟨fun i hi => hk i (fun e' => hi (by subst e'; decide))
    (by simp only [PopW] at hi; omega), hd, hs, hb⟩⟩
theorem lane_body (h : EHyp P) (F : DFacts P) (t : ℕ) (ht : t < P.W) (s : St) (e : ECtx P s)
    (h87 : s.w 87 = t) :
    Fw P.x P.W P.S laneBit s
      (fun s' => s'.w 100 = ((s.w 99).testBit t).toNat ∧ Fr P LaneW s s')
      (17 * opCost P.W P.S) := by
  obtain ⟨hW1, -, hb3, -⟩ := F.lay
  rw [laneBit]
  simp only [seqs_cons2, seqs_one]
  refine Fw.specB (F.shrV 100 99 87 (by decide) (by decide) (by decide))
    ⟨e.bound, by rw [e.w20, h87, e.dlen]; omega, by rw [e.dlen]; exact h.len_lt⟩
    (16 * opCost P.W P.S) le_rfl ?_ (by omega)
  rintro s1 ⟨h100, hk, hd, -, hs, hb⟩
  refine Fw.opL (.band 100 100 107) trivial (fun s2 hs2 => ?_) (by omega)
  have g : Fr P LaneW s1 s2 := fr_opv (.band 100 100 107) trivial hW1
    (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; decide) hs2 hb
  have f1 : Fr P LaneW s s1 := ⟨fun i hi => hk i (fun e' => hi (by subst e'; decide))
    (by simp only [LaneW] at hi; omega), hd, hs, hb⟩
  refine ⟨?_, f1.trans g (fun _ h => h) (fun _ h => h)⟩
  rw [hs2]
  simp only [Op.apply, set_w', if_true]
  rw [h100, hk 107 (by decide) (by decide), e.w107, h87, shr_and_one]
theorem toNat_sum_nonneg (n : ℕ) (f : ℕ → ℤ) (hf : ∀ t, t < n → 0 ≤ f t) :
    (∑ t ∈ Finset.range n, f t).toNat = ∑ t ∈ Finset.range n, (f t).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Int.toNat_add (Finset.sum_nonneg (fun t ht => hf t (by simp at ht; omega)))
        (hf n (by omega)), ih (fun t ht => hf t (by omega))]
theorem blk_kappa (h : EHyp P) (F : DFacts P) (ℓ j : ℕ) (hℓ : ℓ ≤ P.C.depth) (hj : j < P.C.size ℓ) :
    P.lay.blk ℓ j + P.κ * 2 ^ P.WB < 2 ^ P.W := by
  obtain ⟨-, -, -, -, -, -, -, hκK⟩ := F.lay
  have hb := F.blk ℓ j hℓ hj
  have hSB : P.SB = P.WB + P.KB + 3 := rfl
  have : P.κ * 2 ^ P.WB < 2 ^ P.SB := by
    rw [hSB, pow_add, pow_add]
    have : P.κ * 2 ^ P.WB ≤ 2 ^ P.KB * 2 ^ P.WB := Nat.mul_le_mul_right _ hκK
    have h8 : (0 : ℕ) < 2 ^ P.WB * 2 ^ P.KB := by positivity
    nlinarith
  have := h.len_lt
  omega
theorem edgeW_ctx (i : Wd) (hi : EdgeW i) : ¬ CtxW i := by
  simp only [EdgeW] at hi; simp only [CtxW]; omega
theorem horner_cost (P : EP) (cb : ℕ) (hcb : cb ≤ popCost P) :
    30 * opCost P.W P.S + (P.κ + 1) * (cb + 10 * opCost P.W P.S + ctlCost) + 2 * ctlCost ≤
      edgeK P := by
  unfold edgeK EP.stepC
  have : (P.κ + 1) * (cb + 10 * opCost P.W P.S + ctlCost) ≤
      (P.κ + 1) * (popCost P + 20 * (opCost P.W P.S + ctlCost)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega
theorem itemEdge_fw (h : EHyp P) (F : DFacts P) (ℓ i k : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hk : k < P.C.fanin ℓ i) (hv : P.C.vec ℓ i = false) (s : St)
    (e : ECtx P s)
    (h88 : s.w 88 = (P.C.vec (ℓ - 1) (P.C.src ℓ i k)).toNat)
    (h86 : s.w 86 = selCode (P.C.sel ℓ i k)) (h87 : s.w 87 = selLane (P.C.sel ℓ i k))
    (h89 : s.w 89 = P.lay.blk (ℓ - 1) (P.C.src ℓ i k)) :
    Fw P.x P.W P.S itemEdge s
      (fun s' => s'.w 90 = (s.w 90 + (P.C.edgeReg (toRegs P.C (P.dec s.dirty)) ℓ
          (P.C.src ℓ i k) (P.C.sel ℓ i k) 0).toNat) % 2 ^ P.W ∧
        Fr P EdgeW s s' ∧ ECtx P s') (edgeK P) := by
  obtain ⟨hW1, -, hb3, -⟩ := F.lay
  obtain ⟨-, -, hwf⟩ := h.wf ℓ h1 hℓ i hi
  obtain ⟨hsrc, hsel⟩ := hwf k hk
  have hl : s.dirty.length = P.len := e.dlen
  have hℓ' : ℓ - 1 ≤ P.C.depth := by omega
  have hpc := popCost_ge P
  rw [itemEdge]
  cases hvs : P.C.vec (ℓ - 1) (P.C.src ℓ i k)
  · 
    rw [hvs] at h88
    refine Fw.mono (Fw.ite (c := edgeK P - ctlCost) (fun h' => by simp [h88] at h') (fun _ => ?_))
      (fun _ h => h) (by unfold edgeK EP.stepC; omega)
    simp only [seqs_cons2, seqs_one]
    refine Fw.opG (.setDA 89) trivial (fun u1 hu1 => ?_) (by unfold edgeK EP.stepC; omega)
    refine Fw.opG (.loadD 99) trivial (fun u2 hu2 => ?_) (by unfold edgeK EP.stepC; omega)
    refine Fw.opL (.add 90 90 99) trivial (fun u3 hu3 => ?_) (by unfold edgeK EP.stepC; omega)
    have g1 : Fr P EdgeW s u1 := fr_opv (.setDA 89) trivial hW1
      (by intro d hd; simp only [dst, reduceCtorEq] at hd) hu1 e.bound
    have g2 : Fr P EdgeW u1 u2 := fr_opv (.loadD 99) trivial hW1
      (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; decide) hu2 g1.2.2.2
    have g3 : Fr P EdgeW u2 u3 := fr_opv (.add 90 90 99) trivial hW1
      (by intro d hd; simp only [dst, Option.some.injEq] at hd; subst hd; decide) hu3 g2.2.2.2
    have g := (g1.trans g2 (fun _ h => h) (fun _ h => h)).trans g3 (fun _ h => h) (fun _ h => h)
    refine ⟨?_, g, ectx_fr h edgeW_ctx e g⟩
    rw [hu3, hu2, hu1]
    simp only [Op.apply, set_w', if_true, show (90 : Wd) ≠ 99 by decide, if_false]
    rw [h89, F.item s.dirty hl (ℓ - 1) _ hℓ' hsrc hvs]
    congr 2
    cases hs : P.C.sel ℓ i k with
    | al => simp [VC.edgeReg, hs, hvs, toRegs_out]
    | sum => simp [VC.edgeReg, hs, hvs, toRegs_out]
    | lane t =>
      rw [hs] at hsel
      simp only at hsel
      rw [hvs] at hsel; exact absurd hsel.1 (by simp)
  · 
    rw [hvs] at h88
    refine Fw.mono (Fw.ite (c := edgeK P - ctlCost) (fun _ => ?_) (fun h' => by simp [h88] at h'))
      (fun _ h => h) (by unfold edgeK EP.stepC; omega)
    have hB := blk_kappa h F (ℓ - 1) _ hℓ' hsrc
    have hval : ∀ t, t < P.W → (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat < 2 ^ P.κ := by
      intro t _
      obtain ⟨h0, h2⟩ := F.decv s.dirty (ℓ - 1) (P.C.src ℓ i k) t hvs
      have h3 : P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t) < ((2 ^ P.κ : ℕ) : ℤ) := by
        exact_mod_cast h2
      omega
    cases hs : P.C.sel ℓ i k with
    | al =>
      rw [hs] at hsel; simp only at hsel
      rw [hsel hvs] at hv; exact absurd hv (by simp)
    | sum =>
      rw [hs] at h86; simp only [selCode] at h86
      refine Fw.mono (Fw.ite (c := edgeK P - 2 * ctlCost) (fun _ => ?_)
        (fun h' => by simp [h86] at h')) (fun _ h => h) (by unfold edgeK EP.stepC; omega)
      refine Fw.mono (horner_fw h F (popc 100 99) PopW
        (fun i hi => by simp only [PopW] at hi; simp only [CtxW]; omega) (popcntD P.W) (popCost P)
        s (fun s' e' _ => popc_body h F s' e') e _ h89 hB) ?_
        (by have := horner_cost P (popCost P) le_rfl; omega)
      rintro s' ⟨h90, fr, e'⟩
      refine ⟨?_, fr.mono (fun i hi => by simp only [PopW, HornW] at hi; simp only [EdgeW]; omega), e'⟩
      rw [h90]
      congr 2
      have hpl : ∀ j ∈ Finset.range P.κ, 2 ^ j * popcntD P.W
          (rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k) + j * 2 ^ P.WB) P.W) =
          2 ^ j * popcntD P.W (bitsum P.W
            (fun t => (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat.testBit j)) := by
        intro j hj
        rw [F.plane s.dirty hl (ℓ - 1) _ j hℓ' hsrc hvs (Finset.mem_range.mp hj)]
      rw [Finset.sum_congr rfl hpl, sum_planes P.κ P.W _ hval]
      simp only [VC.edgeReg, hvs, if_true, toRegs_out, h.F_eq]
      rw [toNat_sum_nonneg]
      intro t _
      exact (F.decv s.dirty (ℓ - 1) (P.C.src ℓ i k) t hvs).1
    | lane t =>
      rw [hs] at h86 h87 hsel; simp only [selCode] at h86; simp only [selLane] at h87
      simp only at hsel
      have ht : t < P.W := h.F_eq ▸ hsel.2
      refine Fw.mono (Fw.ite (c := edgeK P - 2 * ctlCost) (fun h' => by simp [h86] at h')
        (fun _ => ?_)) (fun _ h => h) (by unfold edgeK EP.stepC; omega)
      refine Fw.mono (horner_fw h F laneBit LaneW
        (fun i hi => by simp only [LaneW] at hi; simp only [CtxW]; omega)
        (fun p => (p.testBit t).toNat) (17 * opCost P.W P.S)
        s (fun s' e' fr => lane_body h F t ht s' e'
          (by rw [fr.1 87 (by simp only [LaneW, HornW]; decide), h87])) e _ h89 hB) ?_
        (by have := horner_cost P (17 * opCost P.W P.S) (by omega); omega)
      rintro s' ⟨h90, fr, e'⟩
      refine ⟨?_, fr.mono (fun i hi => by simp only [LaneW, HornW] at hi; simp only [EdgeW]; omega), e'⟩
      rw [h90]
      congr 2
      have hpl : ∀ j ∈ Finset.range P.κ, 2 ^ j * ((rdBits s.dirty
          (P.lay.blk (ℓ - 1) (P.C.src ℓ i k) + j * 2 ^ P.WB) P.W).testBit t).toNat =
          2 ^ j * ((bitsum P.W (fun t' =>
            (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t')).toNat.testBit j)).testBit t).toNat := by
        intro j hj
        rw [F.plane s.dirty hl (ℓ - 1) _ j hℓ' hsrc hvs (Finset.mem_range.mp hj)]
      rw [Finset.sum_congr rfl hpl, lane_planes P.κ P.W _ t ht (hval t ht)]
      simp [VC.edgeReg, toRegs_out]
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
theorem Fw.opF {M : Wd → Prop} {s0 st : St} {q : Prog} {Q : St → Prop} {c : ℕ} (o : Op)
    (hg : Gd o) (hW : 1 ≤ P.W) (hM : ∀ d, dst o = some d → M d) (fr : Fr P M s0 st)
    (h : ∀ s', s' = o.apply P.x P.W st → Fr P M s0 s' → Fw P.x P.W P.S q s' Q (c - opCost P.W P.S))
    (hc : opCost P.W P.S ≤ c) : Fw P.x P.W P.S (.seq (.op o) q) st Q c :=
  Fw.opG o (gd_ns hg) (fun s' hs' =>
    h s' hs' (fr.trans (fr_opv o hg hW hM hs' fr.2.2.2) (fun _ h => h) (fun _ h => h))) hc
theorem Fw.opFL {M : Wd → Prop} {s0 st : St} {Q : St → Prop} {c : ℕ} (o : Op)
    (hg : Gd o) (hW : 1 ≤ P.W) (hM : ∀ d, dst o = some d → M d) (fr : Fr P M s0 st)
    (h : ∀ s', s' = o.apply P.x P.W st → Fr P M s0 s' → Q s')
    (hc : opCost P.W P.S ≤ c) : Fw P.x P.W P.S (.op o) st Q c :=
  Fw.opL o (gd_ns hg) (fun s' hs' =>
    h s' hs' (fr.trans (fr_opv o hg hW hM hs' fr.2.2.2) (fun _ h => h) (fun _ h => h))) hc
def bcv (W b : ℕ) : ℕ := if b = 0 then 0 else 2 ^ W - 1
theorem bcv_eq (W b : ℕ) : ((if b = 0 then 1 else 0) + (2 ^ W - 1)) % 2 ^ W = bcv W b := by
  have hp : 0 < 2 ^ W := by positivity
  unfold bcv
  split_ifs
  · rw [show 1 + (2 ^ W - 1) = 2 ^ W by omega, Nat.mod_self]
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)]
theorem bcv_testBit (W b t : ℕ) (ht : t < W) : (bcv W b).testBit t = decide (b ≠ 0) := by
  unfold bcv; split_ifs with h <;> simp [h, testBit_ones, ht]
theorem Fw.bcF {M : Wd → Prop} {s0 st : St} {q : Prog} {Q : St → Prop} {c : ℕ} (d b : Wd)
    (hW : 1 ≤ P.W) (hM : M d) (fr : Fr P M s0 st)
    (h : ∀ s', s'.w d = bcv P.W (st.w b) → (∀ i, i ≠ d → s'.w i = st.w i) → s'.da = st.da →
      Fr P M s0 s' → Fw P.x P.W P.S q s' Q (c - 2 * opCost P.W P.S))
    (hc : 2 * opCost P.W P.S ≤ c) : Fw P.x P.W P.S (.seq (bcast d b) q) st Q c := by
  refine Fw.seqB (2 * opCost P.W P.S) ?_ hc
  show Fw P.x P.W P.S (.seq (.op (.eqz d b)) (.op (.dec d))) st _ _
  refine Fw.opF (.eqz d b) trivial hW (fun d' hd => by simp only [dst, Option.some.injEq] at hd; exact hd ▸ hM) fr
    (fun s1 hs1 f1 => ?_) (by omega)
  refine Fw.opFL (.dec d) trivial hW (fun d' hd => by simp only [dst, Option.some.injEq] at hd; exact hd ▸ hM) f1
    (fun s2 hs2 f2 => ?_) (by omega)
  refine h s2 ?_ ?_ ?_ f2
  · rw [hs2, hs1]; simp only [Op.apply, set_w', if_true]; exact bcv_eq _ _
  · intro i hi; rw [hs2, hs1]; simp [Op.apply, hi]
  · rw [hs2, hs1]; simp [Op.apply]
theorem Fw.bcFL {M : Wd → Prop} {s0 st : St} {Q : St → Prop} {c : ℕ} (d b : Wd)
    (hW : 1 ≤ P.W) (hM : M d) (fr : Fr P M s0 st)
    (h : ∀ s', s'.w d = bcv P.W (st.w b) → (∀ i, i ≠ d → s'.w i = st.w i) → s'.da = st.da →
      Fr P M s0 s' → Q s')
    (hc : 2 * opCost P.W P.S ≤ c) : Fw P.x P.W P.S (bcast d b) st Q c := by
  show Fw P.x P.W P.S (.seq (.op (.eqz d b)) (.op (.dec d))) st _ _
  refine Fw.opF (.eqz d b) trivial hW (fun d' hd => by simp only [dst, Option.some.injEq] at hd; exact hd ▸ hM) fr
    (fun s1 hs1 f1 => ?_) (by omega)
  refine Fw.opFL (.dec d) trivial hW (fun d' hd => by simp only [dst, Option.some.injEq] at hd; exact hd ▸ hM) f1
    (fun s2 hs2 f2 => ?_) (by omega)
  refine h s2 ?_ ?_ ?_ f2
  · rw [hs2, hs1]; simp only [Op.apply, set_w', if_true]; exact bcv_eq _ _
  · intro i hi; rw [hs2, hs1]; simp [Op.apply, hi]
  · rw [hs2, hs1]; simp [Op.apply]
theorem pl_mod2 (f : ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ) :
    (∑ j ∈ Finset.range κ, 2 ^ j * f j) % 2 = f 0 % 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, κ = m + 1 := ⟨κ - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have : ∑ j ∈ Finset.range m, 2 ^ (j + 1) * f (j + 1) =
      2 * ∑ j ∈ Finset.range m, 2 ^ j * f (j + 1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [this]; simp
theorem pl_mod4 (f : ℕ → ℕ) (κ : ℕ) (hκ : 2 ≤ κ) :
    (∑ j ∈ Finset.range κ, 2 ^ j * f j) % 4 = (f 0 + 2 * f 1) % 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, κ = m + 2 := ⟨κ - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∑ j ∈ Finset.range m, 2 ^ (j + 1 + 1) * f (j + 1 + 1) =
      4 * ∑ j ∈ Finset.range m, 2 ^ j * f (j + 2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [this]; simp; omega
theorem acc_step (R E : ℕ) :
    decide ((R + E) / 2 % 2 = 1) =
      (decide (R / 2 % 2 = 1) ^^ decide (E / 2 % 2 = 1) ^^
        (decide (R % 2 = 1) && decide (E % 2 = 1))) := by
  have h1 : (R + E) / 2 % 2 = ((R % 4 + E % 4) % 4) / 2 := by omega
  have h2 : R / 2 % 2 = R % 4 / 2 := by omega
  have h3 : E / 2 % 2 = E % 4 / 2 := by omega
  have h4 : R % 2 = R % 4 % 2 := by omega
  have h5 : E % 2 = E % 4 % 2 := by omega
  rw [h1, h2, h3, h4, h5]
  have hr : R % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have he : E % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize R % 4 = r at *
  generalize E % 4 = e at *
  interval_cases r <;> interval_cases e <;> decide
theorem acc_step0 (R E : ℕ) :
    decide ((R + E) % 2 = 1) = (decide (R % 2 = 1) ^^ decide (E % 2 = 1)) := by
  have hr : R % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have he : E % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h1 : (R + E) % 2 = (R % 2 + E % 2) % 2 := by omega
  rw [h1]
  generalize R % 2 = r at *
  generalize E % 2 = e at *
  interval_cases r <;> interval_cases e <;> decide
theorem testBit_one' (n : ℕ) : n.testBit 1 = decide (n / 2 % 2 = 1) := by
  rw [Nat.testBit_succ, Nat.testBit_zero]
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
abbrev KerW (i : Wd) : Prop :=
  (48 ≤ i.val ∧ i.val < 57) ∨ (94 ≤ i.val ∧ i.val ≤ 102) ∨ 108 ≤ i.val

theorem kerW_ctx (i : Wd) (hi : KerW i) : ¬ CtxW i := by
  simp only [KerW] at hi; simp only [CtxW]; omega
theorem Fw.subF {M M' : Wd → Prop} {s0 st : St} {p q : Prog} {Q : St → Prop} {R : St → Prop}
    {c c1 : ℕ} (hp : Fw P.x P.W P.S p st (fun s' => R s' ∧ Fr P M' st s') c1)
    (hM : ∀ i, M' i → M i) (fr : Fr P M s0 st)
    (h : ∀ s', R s' → Fr P M' st s' → Fr P M s0 s' → Fw P.x P.W P.S q s' Q (c - c1))
    (hc : c1 ≤ c) : Fw P.x P.W P.S (.seq p q) st Q c :=
  Fw.seqB c1 (Fw.mono hp (fun s' ⟨hr, f⟩ => h s' hr f (fr.trans f (fun _ h => h) hM)) le_rfl) hc
theorem Fw.popcF (h : EHyp P) (F : DFacts P) {s0 st : St} {q : Prog} {Q : St → Prop} {c : ℕ}
    (d a : Wd) (hd : d.val = 101 ∨ d.val = 102) (ha : a.val = 99) (e0 : ECtx P s0)
    (fr : Fr P KerW s0 st)
    (hk : ∀ s', s'.w d = popcntD P.W (st.w a) →
      (∀ i : Wd, i ≠ d → ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val) → s'.w i = st.w i) →
      Fr P KerW s0 s' → Fw P.x P.W P.S q s' Q (c - popCost P))
    (hc : popCost P ≤ c) : Fw P.x P.W P.S (.seq (popc d a) q) st Q c := by
  obtain ⟨hW1, -, hb3, -⟩ := F.lay
  have e := ectx_fr h kerW_ctx e0 fr
  refine Fw.specB (F.popc d a (by omega) (by omega) (by omega) (by omega))
    ⟨e.bound, by rw [e.w64]; rfl, hW1, by rw [e.w20, e.dlen]; omega,
      by rw [e.dlen]; exact h.len_lt⟩ (popCost P) le_rfl ?_ hc
  rintro s' ⟨hd', hk', hdi, -, hs, hb⟩
  refine hk s' hd' hk' (fr.trans ⟨fun i hi => hk' i (fun e' => hi (by subst e'; simp only [KerW]; omega))
    (by simp only [KerW] at hi; omega), hdi, hs, hb⟩ (fun _ h => h) (fun _ h => h))
theorem tail_fw (hW : 1 ≤ P.W) (s0 st : St) (fr : Fr P KerW s0 st) (V : ℕ)
    (hV : st.w 101 = V) (h107 : st.w 107 = 1) :
    Fw P.x P.W P.S (seqs [.op (.band 102 101 107), bcast 99 102, .op (.shr 102 101),
        .op (.band 102 102 107), bcast 100 102]) st
      (fun s' => s'.w 99 = bcv P.W (V % 2) ∧ s'.w 100 = bcv P.W (V / 2 % 2) ∧ Fr P KerW s0 s')
      (7 * opCost P.W P.S) := by
  refine Fw.opF (.band 102 101 107) trivial hW (by ((intro d hd; cases hd <;> decide))) fr (fun s1 hs1 f1 => ?_) (by omega)
  have e1 : s1.w 102 = V % 2 := by
    rw [hs1]; simp [Op.apply, hV, h107, Nat.and_one_is_mod]
  have e1' : s1.w 101 = V := by rw [hs1]; simp [Op.apply, hV]
  have e1'' : s1.w 107 = 1 := by rw [hs1]; simp [Op.apply, h107]
  refine Fw.bcF 99 102 hW (by decide) f1 (fun s2 h99 hk2 _ f2 => ?_) (by omega)
  refine Fw.opF (.shr 102 101) trivial hW (by ((intro d hd; cases hd <;> decide))) f2 (fun s3 hs3 f3 => ?_) (by omega)
  have e3 : s3.w 102 = V / 2 := by rw [hs3]; simp [Op.apply, hk2 101 (by decide), e1']
  have e3' : s3.w 99 = bcv P.W (V % 2) := by rw [hs3]; simp [Op.apply, h99, e1]
  have e3'' : s3.w 107 = 1 := by rw [hs3]; simp [Op.apply, hk2 107 (by decide), e1'']
  refine Fw.opF (.band 102 102 107) trivial hW (by ((intro d hd; cases hd <;> decide))) f3 (fun s4 hs4 f4 => ?_) (by omega)
  have e4 : s4.w 102 = V / 2 % 2 := by
    rw [hs4]; simp [Op.apply, e3, e3'', Nat.and_one_is_mod]
  have e4' : s4.w 99 = bcv P.W (V % 2) := by rw [hs4]; simp [Op.apply, e3']
  refine Fw.bcFL 100 102 hW (by decide) f4 (fun s5 h100 hk5 _ f5 => ⟨?_, ?_, f5⟩) (by omega)
  · rw [hk5 99 (by decide), e4']
  · rw [h100, e4]
theorem kItem (h : EHyp P) (F : DFacts P) (s : St) (e : ECtx P s) :
    Fw P.x P.W P.S (seqs [.op (.setDA 89), .op (.loadD 101), .op (.band 102 101 107),
        bcast 99 102, .op (.shr 102 101), .op (.band 102 102 107), bcast 100 102]) s
      (fun s' => s'.w 99 = bcv P.W (rdBits s.dirty (s.w 89) P.W % 2) ∧
        s'.w 100 = bcv P.W (rdBits s.dirty (s.w 89) P.W / 2 % 2) ∧ Fr P KerW s s')
      (9 * opCost P.W P.S) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  refine Fw.opF (.setDA 89) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl KerW s e.bound) (fun s1 hs1 f1 => ?_)
    (by omega)
  refine Fw.opF (.loadD 101) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  refine Fw.mono (tail_fw hW1 s s2 f2 _ ?_ ?_) (fun _ h => h) (by omega)
  · rw [hs2, hs1]; simp [Op.apply]
  · rw [hs2, hs1]; simp [Op.apply, e.w107]
theorem kSum (h : EHyp P) (F : DFacts P) (s : St) (e : ECtx P s) (B : ℕ) (hB : s.w 89 = B)
    (hBl : B + 2 ^ P.WB < 2 ^ P.W) :
    Fw P.x P.W P.S (seqs [.op (.setDA 89), .op (.loadD 99), popc 101 99, .op (.add 98 89 69),
        .op (.setDA 98), .op (.loadD 99), popc 102 99, .op (.add 102 102 102),
        .op (.add 101 101 102), .op (.band 102 101 107), bcast 99 102, .op (.shr 102 101),
        .op (.band 102 102 107), bcast 100 102]) s
      (fun s' =>
        s'.w 99 = bcv P.W ((popcntD P.W (rdBits s.dirty B P.W) +
          (popcntD P.W (rdBits s.dirty (B + 2 ^ P.WB) P.W) +
            popcntD P.W (rdBits s.dirty (B + 2 ^ P.WB) P.W)) % 2 ^ P.W) % 2 ^ P.W % 2) ∧
        s'.w 100 = bcv P.W ((popcntD P.W (rdBits s.dirty B P.W) +
          (popcntD P.W (rdBits s.dirty (B + 2 ^ P.WB) P.W) +
            popcntD P.W (rdBits s.dirty (B + 2 ^ P.WB) P.W)) % 2 ^ P.W) % 2 ^ P.W / 2 % 2) ∧
        Fr P KerW s s')
      (16 * opCost P.W P.S + 2 * popCost P) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  have hpc := popCost_ge P
  refine Fw.opF (.setDA 89) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl KerW s e.bound) (fun s1 hs1 f1 => ?_)
    (by omega)
  refine Fw.opF (.loadD 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  have e2 : s2.w 99 = rdBits s.dirty B P.W := by rw [hs2, hs1]; simp [Op.apply, hB]
  have e2a : s2.w 89 = B := by rw [hs2, hs1]; simp [Op.apply, hB]
  have e2b : s2.w 69 = 2 ^ P.WB := by rw [hs2, hs1]; simp [Op.apply, e.w69]
  refine Fw.popcF h F 101 99 (by decide) rfl e f2 (fun s3 h3 hk3 f3 => ?_) (by omega)
  refine Fw.opF (.add 98 89 69) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f3 (fun s4 hs4 f4 => ?_) (by omega)
  have e4 : s4.w 98 = B + 2 ^ P.WB := by
    rw [hs4]; simp [Op.apply, hk3 89 (by decide) (by decide), hk3 69 (by decide) (by decide), e2a,
      e2b, Nat.mod_eq_of_lt hBl]
  refine Fw.opF (.setDA 98) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f4 (fun s5 hs5 f5 => ?_) (by omega)
  refine Fw.opF (.loadD 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f5 (fun s6 hs6 f6 => ?_) (by omega)
  have e6 : s6.w 99 = rdBits s.dirty (B + 2 ^ P.WB) P.W := by
    rw [hs6, hs5]; simp [Op.apply, e4]; rw [f4.2.1]
  have e6a : s6.w 101 = popcntD P.W (rdBits s.dirty B P.W) := by
    rw [hs6, hs5, hs4]; simp [Op.apply, h3, e2]
  refine Fw.popcF h F 102 99 (by decide) rfl e f6 (fun s7 h7 hk7 f7 => ?_) (by omega)
  refine Fw.opF (.add 102 102 102) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f7 (fun s8 hs8 f8 => ?_) (by omega)
  refine Fw.opF (.add 101 101 102) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f8 (fun s9 hs9 f9 => ?_) (by omega)
  have e7 := hk7 101 (by decide) (by decide)
  have e7b := hk7 107 (by decide) (by decide)
  have e107 : s6.w 107 = 1 := by
    rw [f6.1 107 (by simp only [KerW]; decide), e.w107]
  refine Fw.mono (tail_fw hW1 s s9 f9 _ ?_ ?_) (fun _ h => h) (by omega)
  · rw [hs9, hs8]; simp [Op.apply, h7, e6, e7, e6a]
  · rw [hs9, hs8]; simp [Op.apply, e7b, e107]
theorem kLane (h : EHyp P) (F : DFacts P) (s : St) (e : ECtx P s) (B t : ℕ) (hB : s.w 89 = B)
    (hBl : B + 2 ^ P.WB < 2 ^ P.W) (ht : t < P.W) (h87 : s.w 87 = t) :
    Fw P.x P.W P.S (seqs [.op (.setDA 89), .op (.loadD 99), laneBit, bcast 101 100,
        .op (.add 98 89 69), .op (.setDA 98), .op (.loadD 99), laneBit, bcast 102 100,
        .op (.copy 99 101), .op (.copy 100 102)]) s
      (fun s' => s'.w 99 = bcv P.W ((rdBits s.dirty B P.W).testBit t).toNat ∧
        s'.w 100 = bcv P.W ((rdBits s.dirty (B + 2 ^ P.WB) P.W).testBit t).toNat ∧
        Fr P KerW s s')
      (45 * opCost P.W P.S) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  have hLK : ∀ i, LaneW i → KerW i := fun i hi => by simp only [LaneW] at hi; simp only [KerW]; omega
  refine Fw.opF (.setDA 89) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl KerW s e.bound) (fun s1 hs1 f1 => ?_)
    (by omega)
  refine Fw.opF (.loadD 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  have e2 : s2.w 99 = rdBits s.dirty B P.W := by rw [hs2, hs1]; simp [Op.apply, hB]
  have e2c : ECtx P s2 := ectx_fr h kerW_ctx e f2
  have e2d : s2.w 87 = t := by rw [hs2, hs1]; simp [Op.apply, h87]
  refine Fw.subF (lane_body h F t ht s2 e2c e2d) hLK f2 (fun s3 h3 g3 f3 => ?_) (by omega)
  refine Fw.bcF 101 100 hW1 (by simp only [KerW]; decide) f3 (fun s4 h4 hk4 _ f4 => ?_) (by omega)
  refine Fw.opF (.add 98 89 69) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f4 (fun s5 hs5 f5 => ?_) (by omega)
  have e5 : s5.w 98 = B + 2 ^ P.WB := by
    rw [hs5]; simp [Op.apply, hk4 89 (by decide), hk4 69 (by decide),
      g3.1 89 (by simp only [LaneW]; decide), g3.1 69 (by simp only [LaneW]; decide),
      hs2, hs1, hB, e.w69, Nat.mod_eq_of_lt hBl]
  refine Fw.opF (.setDA 98) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f5 (fun s6 hs6 f6 => ?_) (by omega)
  refine Fw.opF (.loadD 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f6 (fun s7 hs7 f7 => ?_) (by omega)
  have e7 : s7.w 99 = rdBits s.dirty (B + 2 ^ P.WB) P.W := by
    rw [hs7, hs6]; simp [Op.apply, e5]; rw [f5.2.1]
  have e7a : s7.w 101 = bcv P.W ((rdBits s.dirty B P.W).testBit t).toNat := by
    rw [hs7, hs6, hs5]; simp [Op.apply, h4, h3, e2]
  have e7c : ECtx P s7 := ectx_fr h kerW_ctx e f7
  have e7d : s7.w 87 = t := by rw [f7.1 87 (by simp only [KerW]; decide), h87]
  refine Fw.subF (lane_body h F t ht s7 e7c e7d) hLK f7 (fun s8 h8 g8 f8 => ?_) (by omega)
  refine Fw.bcF 102 100 hW1 (by simp only [KerW]; decide) f8 (fun s9 h9 hk9 _ f9 => ?_) (by omega)
  refine Fw.opF (.copy 99 101) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f9 (fun s10 hs10 f10 => ?_) (by omega)
  refine Fw.opFL (.copy 100 102) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f10 (fun s11 hs11 f11 => ⟨?_, ?_, f11⟩)
    (by omega)
  · rw [hs11, hs10]
    simp [Op.apply, hk9 101 (by decide), g8.1 101 (by simp only [LaneW]; decide), e7a]
  · rw [hs11, hs10]; simp [Op.apply, h9, h8, e7]
theorem kAl (F : DFacts P) (s : St) (e : ECtx P s) (B : ℕ) (hB : s.w 89 = B)
    (hBl : B + 2 ^ P.WB < 2 ^ P.W) :
    Fw P.x P.W P.S (seqs [.op (.setDA 89), .op (.loadD 99), .op (.add 98 89 69), .op (.setDA 98),
        .op (.loadD 100)]) s
      (fun s' => s'.w 99 = rdBits s.dirty B P.W ∧
        s'.w 100 = rdBits s.dirty (B + 2 ^ P.WB) P.W ∧ Fr P KerW s s')
      (5 * opCost P.W P.S) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  refine Fw.opF (.setDA 89) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl KerW s e.bound) (fun s1 hs1 f1 => ?_)
    (by omega)
  refine Fw.opF (.loadD 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  refine Fw.opF (.add 98 89 69) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f2 (fun s3 hs3 f3 => ?_) (by omega)
  refine Fw.opF (.setDA 98) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f3 (fun s4 hs4 f4 => ?_) (by omega)
  refine Fw.opFL (.loadD 100) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f4 (fun s5 hs5 f5 => ⟨?_, ?_, f5⟩) (by omega)
  · rw [hs5, hs4, hs3, hs2, hs1]; simp [Op.apply, hB]
  · rw [hs5, hs4, hs3, hs2, hs1]; simp [Op.apply, hB, e.w69, Nat.mod_eq_of_lt hBl]
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
def Ev (P : EP) (Dt : List Bool) (ℓ i k t : ℕ) : ℕ :=
  (P.C.edgeReg (toRegs P.C (P.dec Dt)) ℓ (P.C.src ℓ i k) (P.C.sel ℓ i k) t).toNat
def vk : Prog :=
  .ite 88
    (.ite 86
      (seqs [.op (.setDA 89), .op (.loadD 99), popc 101 99, .op (.add 98 89 69), .op (.setDA 98),
        .op (.loadD 99), popc 102 99, .op (.add 102 102 102), .op (.add 101 101 102),
        .op (.band 102 101 107), bcast 99 102, .op (.shr 102 101), .op (.band 102 102 107),
        bcast 100 102])
      (seqs [.op (.shr 101 86),
        .ite 101
          (seqs [.op (.setDA 89), .op (.loadD 99), laneBit, bcast 101 100,
            .op (.add 98 89 69), .op (.setDA 98), .op (.loadD 99), laneBit, bcast 102 100,
            .op (.copy 99 101), .op (.copy 100 102)])
          (seqs [.op (.setDA 89), .op (.loadD 99), .op (.add 98 89 69), .op (.setDA 98),
            .op (.loadD 100)])]))
    (seqs [.op (.setDA 89), .op (.loadD 101), .op (.band 102 101 107), bcast 99 102,
      .op (.shr 102 101), .op (.band 102 102 107), bcast 100 102])
theorem vecEdge_eq : vecEdge = seqs [vk, .op (.band 101 90 99), .op (.bxor 90 90 99),
    .op (.bxor 91 91 100), .op (.bxor 91 91 101)] := rfl
theorem bcv_b0 (W n t : ℕ) (ht : t < W) : (bcv W (n % 2)).testBit t = decide (n % 2 = 1) := by
  rw [bcv_testBit _ _ _ ht]; exact decide_eq_decide.mpr (by omega)
theorem bcv_b1 (W n t : ℕ) (ht : t < W) :
    (bcv W (n / 2 % 2)).testBit t = decide (n / 2 % 2 = 1) := by
  rw [bcv_testBit _ _ _ ht]; exact decide_eq_decide.mpr (by omega)
theorem bcv_bb (W t : ℕ) (b : Bool) (ht : t < W) : (bcv W b.toNat).testBit t = b := by
  rw [bcv_testBit _ _ _ ht]; cases b <;> simp
theorem vk_cost (P : EP) (hκ : 1 ≤ P.κ) : 50 * opCost P.W P.S + 2 * popCost P + 3 * ctlCost + 4 * opCost P.W P.S
    ≤ edgeK P := by
  unfold edgeK EP.stepC
  have : 2 * (popCost P + 20 * (opCost P.W P.S + ctlCost)) ≤
      (P.κ + 1) * (popCost P + 20 * (opCost P.W P.S + ctlCost)) := by
    apply Nat.mul_le_mul_right
    omega
  omega
theorem mod2_of_dvd (W a b : ℕ) (hW : 1 ≤ W) : (a + b % 2 ^ W) % 2 ^ W % 2 = (a + b) % 2 := by
  have h2 : 2 ∣ 2 ^ W := dvd_pow_self 2 (by omega)
  have := Nat.mod_mod_of_dvd (a + b % 2 ^ W) h2
  have := Nat.mod_mod_of_dvd b h2
  omega
theorem mod4_of_dvd (W a b : ℕ) (hW : 2 ≤ W) : (a + b % 2 ^ W) % 2 ^ W % 4 = (a + b) % 4 := by
  have h4 : 4 ∣ 2 ^ W := by
    rw [show 4 = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hW
  have := Nat.mod_mod_of_dvd (a + b % 2 ^ W) h4
  have := Nat.mod_mod_of_dvd b h4
  omega
theorem vk_fw (h : EHyp P) (F : DFacts P) (ℓ i k : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hk : k < P.C.fanin ℓ i) (s : St) (e : ECtx P s)
    (h88 : s.w 88 = (P.C.vec (ℓ - 1) (P.C.src ℓ i k)).toNat)
    (h86 : s.w 86 = selCode (P.C.sel ℓ i k)) (h87 : s.w 87 = selLane (P.C.sel ℓ i k))
    (h89 : s.w 89 = P.lay.blk (ℓ - 1) (P.C.src ℓ i k)) :
    Fw P.x P.W P.S vk s
      (fun s' => (∀ t, t < P.W → (s'.w 99).testBit t = decide (Ev P s.dirty ℓ i k t % 2 = 1)) ∧
        ((2 ≤ P.κ ∨ P.C.vec (ℓ - 1) (P.C.src ℓ i k) = false) → ∀ t, t < P.W →
          (s'.w 100).testBit t = decide (Ev P s.dirty ℓ i k t / 2 % 2 = 1)) ∧
        Fr P KerW s s')
      (edgeK P - 4 * opCost P.W P.S) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  obtain ⟨-, -, hwf⟩ := h.wf ℓ h1 hℓ i hi
  obtain ⟨hsrc, hsel⟩ := hwf k hk
  have hl : s.dirty.length = P.len := e.dlen
  have hℓ' : ℓ - 1 ≤ P.C.depth := by omega
  have hcost := vk_cost P h.κ_le.1
  have hpc := popCost_ge P
  have hκW := h.κ_le
  unfold vk
  cases hvs : P.C.vec (ℓ - 1) (P.C.src ℓ i k)
  · 
    rw [hvs] at h88
    refine Fw.mono (Fw.ite (c := 9 * opCost P.W P.S) (fun h' => by simp [h88] at h')
      (fun _ => kItem h F s e)) ?_ (by omega)
    rintro s' ⟨h99, h100, fr⟩
    have hV : rdBits s.dirty (s.w 89) P.W =
        (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) 0)).toNat := by
      rw [h89]; exact F.item s.dirty hl (ℓ - 1) _ hℓ' hsrc hvs
    have hE : ∀ t, Ev P s.dirty ℓ i k t =
        (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) 0)).toNat := by
      intro t; unfold Ev
      cases hs : P.C.sel ℓ i k with
      | al => simp [VC.edgeReg, hvs, toRegs_out]
      | sum => simp [VC.edgeReg, hvs, toRegs_out]
      | lane t' =>
        rw [hs] at hsel; simp only at hsel; rw [hvs] at hsel; exact absurd hsel.1 (by simp)
    refine ⟨fun t ht => ?_, fun _ t ht => ?_, fr⟩
    · rw [h99, hE, ← hV]; exact bcv_b0 _ _ _ ht
    · rw [h100, hE, ← hV]; exact bcv_b1 _ _ _ ht
  · 
    rw [hvs] at h88
    have hB := blk_kappa h F (ℓ - 1) _ hℓ' hsrc
    have hBl : P.lay.blk (ℓ - 1) (P.C.src ℓ i k) + 2 ^ P.WB < 2 ^ P.W := by
      have := Nat.le_mul_of_pos_left (2 ^ P.WB) (show 0 < P.κ by omega)
      omega
    have hval : ∀ t, t < P.W →
        (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat < 2 ^ P.κ := by
      intro t _
      obtain ⟨h0, h2⟩ := F.decv s.dirty (ℓ - 1) (P.C.src ℓ i k) t hvs
      have h3 : P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t) < ((2 ^ P.κ : ℕ) : ℤ) := by
        exact_mod_cast h2
      omega
    have hp0 : rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k)) P.W =
        bitsum P.W (fun t => (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat.testBit 0) := by
      have := F.plane s.dirty hl (ℓ - 1) _ 0 hℓ' hsrc hvs (by omega)
      simpa using this
    have hp1 : 2 ≤ P.κ → rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k) + 2 ^ P.WB) P.W =
        bitsum P.W (fun t => (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat.testBit 1) := by
      intro hk2
      have := F.plane s.dirty hl (ℓ - 1) _ 1 hℓ' hsrc hvs (by omega)
      simpa using this
    refine Fw.mono (Fw.ite (c := edgeK P - 4 * opCost P.W P.S - ctlCost) (fun _ => ?_)
      (fun h' => by simp [h88] at h')) (fun _ h => h) (by unfold ctlCost at *; omega)
    cases hs : P.C.sel ℓ i k with
    | sum =>
      rw [hs] at h86; simp only [selCode] at h86
      refine Fw.mono (Fw.ite (c := 16 * opCost P.W P.S + 2 * popCost P)
        (fun _ => kSum h F s e _ h89 hBl) (fun h' => by simp [h86] at h')) ?_
        (by unfold ctlCost at *; omega)
      rintro s' ⟨h99, h100, fr⟩
      have hE : ∀ t, Ev P s.dirty ℓ i k t = ∑ t' ∈ Finset.range P.W,
          (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t')).toNat := by
        intro t; unfold Ev; rw [hs]
        simp only [VC.edgeReg, hvs, if_true, toRegs_out, h.F_eq]
        rw [toNat_sum_nonneg]
        intro t' _
        exact (F.decv s.dirty (ℓ - 1) (P.C.src ℓ i k) t' hvs).1
      have hsum := sum_planes P.κ P.W _ hval
      refine ⟨fun t ht => ?_, fun hG t ht => ?_, fr⟩
      · rw [h99, bcv_b0 _ _ _ ht]
        apply decide_eq_decide.mpr
        rw [mod2_of_dvd _ _ _ hW1, hE, ← hsum, pl_mod2 _ _ h.κ_le.1, ← hp0]
        omega
      · have hk2 : 2 ≤ P.κ := hG.resolve_right (by simp)
        rw [h100, bcv_b1 _ _ _ ht]
        apply decide_eq_decide.mpr
        have h4 := mod4_of_dvd P.W (popcntD P.W (rdBits s.dirty (P.lay.blk (ℓ - 1)
          (P.C.src ℓ i k)) P.W)) (popcntD P.W (rdBits s.dirty (P.lay.blk (ℓ - 1)
          (P.C.src ℓ i k) + 2 ^ P.WB) P.W) + popcntD P.W (rdBits s.dirty (P.lay.blk (ℓ - 1)
          (P.C.src ℓ i k) + 2 ^ P.WB) P.W)) (by omega)
        have h5 := pl_mod4 (fun j => popcntD P.W (bitsum P.W (fun t =>
          (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat.testBit j))) _ hk2
        rw [hsum] at h5
        rw [← hp0, ← hp1 hk2] at h5
        rw [hE]
        omega
    | lane t0 =>
      rw [hs] at h86 h87 hsel; simp only [selCode] at h86; simp only [selLane] at h87
      simp only at hsel
      have ht0 : t0 < P.W := h.F_eq ▸ hsel.2
      refine Fw.mono (Q := fun s' => s'.w 99 = bcv P.W ((rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k)) P.W).testBit t0).toNat ∧
          s'.w 100 = bcv P.W ((rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k) + 2 ^ P.WB) P.W).testBit t0).toNat ∧
          Fr P KerW s s')
        (Fw.ite (c := 50 * opCost P.W P.S + ctlCost) (fun h' => by simp [h86] at h')
        (fun _ => ?_)) ?_ (by unfold ctlCost at *; omega)
      · refine Fw.opF (.shr 101 86) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl KerW s e.bound)
          (fun s1 hs1 f1 => ?_) (by omega)
        have e1 : s1.w 101 = 1 := by rw [hs1]; simp [Op.apply, h86]
        have ec1 : ECtx P s1 := ectx_fr h kerW_ctx e f1
        have hB1 : s1.w 89 = P.lay.blk (ℓ - 1) (P.C.src ℓ i k) := by
          rw [hs1]; simp [Op.apply, h89]
        have h871 : s1.w 87 = t0 := by rw [hs1]; simp [Op.apply, h87]
        have hd1 : s1.dirty = s.dirty := f1.2.1
        refine Fw.mono (Fw.ite (c := 45 * opCost P.W P.S)
          (fun _ => kLane h F s1 ec1 _ t0 hB1 hBl ht0 h871) (fun h' => by simp [e1] at h'))
          (fun s' ⟨a, b, f⟩ => ⟨by rw [a, hd1], by rw [b, hd1],
            f1.trans f (fun _ h => h) (fun _ h => h)⟩) (by unfold ctlCost at *; omega)
      · rintro s' ⟨h99, h100, fr⟩
        have hE : ∀ t, Ev P s.dirty ℓ i k t =
            (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t0)).toNat := by
          intro t; unfold Ev; rw [hs]; simp [VC.edgeReg, toRegs_out]
        refine ⟨fun t ht => ?_, fun hG t ht => ?_, fr⟩
        · rw [h99, bcv_bb _ _ _ ht, hp0, bitsum_testBit, hE, Nat.testBit_zero]
          simp [ht0]
        · have hk2 : 2 ≤ P.κ := hG.resolve_right (by simp)
          rw [h100, bcv_bb _ _ _ ht, hp1 hk2, bitsum_testBit, hE, testBit_one']
          simp [ht0]
    | al =>
      rw [hs] at h86; simp only [selCode] at h86
      refine Fw.mono (Q := fun s' => s'.w 99 = rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k)) P.W ∧
          s'.w 100 = rdBits s.dirty (P.lay.blk (ℓ - 1) (P.C.src ℓ i k) + 2 ^ P.WB) P.W ∧ Fr P KerW s s')
        (Fw.ite (c := 50 * opCost P.W P.S + ctlCost) (fun h' => by simp [h86] at h')
        (fun _ => ?_)) ?_ (by unfold ctlCost at *; omega)
      · refine Fw.opF (.shr 101 86) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl KerW s e.bound)
          (fun s1 hs1 f1 => ?_) (by omega)
        have e1 : s1.w 101 = 0 := by rw [hs1]; simp [Op.apply, h86]
        have ec1 : ECtx P s1 := ectx_fr h kerW_ctx e f1
        have hB1 : s1.w 89 = P.lay.blk (ℓ - 1) (P.C.src ℓ i k) := by
          rw [hs1]; simp [Op.apply, h89]
        have hd1 : s1.dirty = s.dirty := f1.2.1
        refine Fw.mono (Fw.ite (c := 5 * opCost P.W P.S) (fun h' => by simp [e1] at h')
          (fun _ => kAl F s1 ec1 _ hB1 hBl))
          (fun s' ⟨a, b, f⟩ => ⟨by rw [a, hd1], by rw [b, hd1],
            f1.trans f (fun _ h => h) (fun _ h => h)⟩) (by unfold ctlCost at *; omega)
      · rintro s' ⟨h99, h100, fr⟩
        have hE : ∀ t, Ev P s.dirty ℓ i k t =
            (P.dec s.dirty (.out (ℓ - 1) (P.C.src ℓ i k) t)).toNat := by
          intro t; unfold Ev; rw [hs]; simp [VC.edgeReg, toRegs_out, hvs]
        refine ⟨fun t ht => ?_, fun hG t ht => ?_, fr⟩
        · rw [h99, hp0, bitsum_testBit, hE, Nat.testBit_zero]
          simp [ht]
        · have hk2 : 2 ≤ P.κ := hG.resolve_right (by simp)
          rw [h100, hp1 hk2, bitsum_testBit, hE, testBit_one']
          simp [ht]
theorem vecEdge_fw (h : EHyp P) (F : DFacts P) (ℓ i k : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hk : k < P.C.fanin ℓ i) (s : St) (e : ECtx P s)
    (h88 : s.w 88 = (P.C.vec (ℓ - 1) (P.C.src ℓ i k)).toNat)
    (h86 : s.w 86 = selCode (P.C.sel ℓ i k)) (h87 : s.w 87 = selLane (P.C.sel ℓ i k))
    (h89 : s.w 89 = P.lay.blk (ℓ - 1) (P.C.src ℓ i k)) :
    Fw P.x P.W P.S vecEdge s
      (fun s' => (∀ t, t < P.W → (s'.w 90).testBit t =
          ((s.w 90).testBit t ^^ decide (Ev P s.dirty ℓ i k t % 2 = 1))) ∧
        ((2 ≤ P.κ ∨ P.C.vec (ℓ - 1) (P.C.src ℓ i k) = false) → ∀ t, t < P.W →
          (s'.w 91).testBit t = ((s.w 91).testBit t ^^ decide (Ev P s.dirty ℓ i k t / 2 % 2 = 1) ^^
            ((s.w 90).testBit t && decide (Ev P s.dirty ℓ i k t % 2 = 1)))) ∧
        Fr P EdgeW s s' ∧ ECtx P s')
      (edgeK P) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  have hcost := vk_cost P h.κ_le.1
  have hKE : ∀ i, KerW i → EdgeW i := fun i hi => by
    simp only [KerW] at hi; simp only [EdgeW]; omega
  rw [vecEdge_eq]
  refine Fw.seqB (edgeK P - 4 * opCost P.W P.S) (Fw.mono (vk_fw h F ℓ i k h1 hℓ hi hk s e h88 h86
    h87 h89) (fun s1 ⟨a, b, f⟩ => ?_) le_rfl) (by omega)
  have f1 : Fr P EdgeW s s1 := f.mono hKE
  have e90 : s1.w 90 = s.w 90 := f.1 90 (by simp only [KerW]; decide)
  have e91 : s1.w 91 = s.w 91 := f.1 91 (by simp only [KerW]; decide)
  refine Fw.opF (.band 101 90 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  refine Fw.opF (.bxor 90 90 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f2 (fun s3 hs3 f3 => ?_) (by omega)
  refine Fw.opF (.bxor 91 91 100) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f3 (fun s4 hs4 f4 => ?_) (by omega)
  refine Fw.opFL (.bxor 91 91 101) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f4 (fun s5 hs5 f5 => ?_) (by omega)
  have v90 : s5.w 90 = s1.w 90 ^^^ s1.w 99 := by
    rw [hs5, hs4, hs3, hs2]; simp [Op.apply]
  have v91 : s5.w 91 = (s1.w 91 ^^^ s1.w 100) ^^^ (s1.w 90 &&& s1.w 99) := by
    rw [hs5, hs4, hs3, hs2]; simp [Op.apply]
  refine ⟨fun t ht => ?_, fun hG t ht => ?_, f5, ectx_fr h (fun i hi => by
    simp only [EdgeW] at hi; simp only [CtxW]; omega) e f5⟩
  · rw [v90, Nat.testBit_xor, a t ht, e90]
  · rw [v91, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, a t ht, b hG t ht, e90, e91]
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
abbrev LoopW (i : Wd) : Prop :=
  (40 ≤ i.val ∧ i.val < 64) ∨ (84 ≤ i.val ∧ i.val ≤ 91) ∨ (93 ≤ i.val ∧ i.val ≤ 102) ∨
    108 ≤ i.val
abbrev PreW (i : Wd) : Prop :=
  (40 ≤ i.val ∧ i.val < 64) ∨ (85 ≤ i.val ∧ i.val ≤ 89) ∨ 108 ≤ i.val
theorem preW_ctx (i : Wd) (hi : PreW i) : ¬ CtxW i := by
  simp only [PreW] at hi; simp only [CtxW]; omega
theorem loopW_ctx (i : Wd) (hi : LoopW i) : ¬ CtxW i := by
  simp only [LoopW] at hi; simp only [CtxW]; omega
def Racc (P : EP) (Dt : List Bool) (ℓ i k t : ℕ) : ℕ :=
  ∑ k' ∈ Finset.range k, Ev P Dt ℓ i k' t
theorem Racc_succ (P : EP) (Dt : List Bool) (ℓ i k t : ℕ) :
    Racc P Dt ℓ i (k + 1) t = Racc P Dt ℓ i k t + Ev P Dt ℓ i k t :=
  Finset.sum_range_succ _ _
def GoodK (P : EP) (ℓ i k : ℕ) : Prop :=
  2 ≤ P.κ ∨ ∀ k', k' < k → P.C.vec (ℓ - 1) (P.C.src ℓ i k') = false
theorem GoodK_succ {ℓ i k : ℕ} (hg : GoodK P ℓ i (k + 1)) :
    GoodK P ℓ i k ∧ (2 ≤ P.κ ∨ P.C.vec (ℓ - 1) (P.C.src ℓ i k) = false) := by
  rcases hg with hg | hg
  · exact ⟨Or.inl hg, Or.inl hg⟩
  · exact ⟨Or.inr (fun k' hk' => hg k' (by omega)), Or.inr (hg k (by omega))⟩
def AccInv (P : EP) (Dt : List Bool) (ℓ i k : ℕ) (st : St) : Prop :=
  (P.C.vec ℓ i = false → st.w 90 = Racc P Dt ℓ i k 0 % 2 ^ P.W) ∧
  (P.C.vec ℓ i = true →
    (∀ t, t < P.W → (st.w 90).testBit t = decide (Racc P Dt ℓ i k t % 2 = 1)) ∧
    (GoodK P ℓ i k → ∀ t, t < P.W → (st.w 91).testBit t = decide (Racc P Dt ℓ i k t / 2 % 2 = 1)))
def LInv (P : EP) (ℓ i : ℕ) (s0 st : St) : Prop :=
  ECtx P st ∧ Fr P LoopW s0 st ∧ st.w 84 ≤ P.C.fanin ℓ i ∧
    st.w 93 = (if st.w 84 < P.C.fanin ℓ i then 1 else 0) ∧ AccInv P s0.dirty ℓ i (st.w 84) st
theorem Fw.descF (h : EHyp P) {pre : St → Prop} {post : St → St → Prop} {p q : Prog}
    {Q : St → Prop} {c : ℕ} (hd : Desc P.x P.W P.S P.Inv p pre post P.cD) {s0 st : St}
    (e0 : ECtx P s0) (fr : Fr P PreW s0 st) (hp : pre st)
    (k : ∀ s', post st s' → (∀ i : Wd, (i.val < 43 ∨ 64 ≤ i.val) → s'.w i = st.w i) →
      Fr P PreW s0 s' → Fw P.x P.W P.S q s' Q (c - P.cD))
    (hc : P.cD ≤ c) : Fw P.x P.W P.S (.seq p q) st Q c := by
  have e := ectx_fr h preW_ctx e0 fr
  refine Fw.specB hd ⟨e.inv, hp, e.bound⟩ P.cD le_rfl ?_ hc
  rintro s' ⟨hpo, hk, -, hdi, hs, hb⟩
  refine k s' hpo hk (fr.trans (show Fr P (fun i : Wd => 43 ≤ i.val ∧ i.val < 64) st s' from
    ⟨fun i hi => hk i (by omega), hdi, hs, hb⟩) (fun _ h => h) (fun i h => by
      simp only [PreW]; omega))
theorem Fw.blkF (h : EHyp P) (F : DFacts P) {q : Prog} {Q : St → Prop} {c : ℕ} {s0 st : St}
    (e0 : ECtx P s0) (fr : Fr P PreW s0 st)
    (ha : st.w 67 + (st.w 71 * 2 ^ st.w 17 + st.w 85) * 2 ^ st.w 66 < 2 ^ P.W)
    (k : ∀ s', s'.w 89 = st.w 67 + (st.w 71 * 2 ^ st.w 17 + st.w 85) * 2 ^ st.w 66 →
      (∀ i : Wd, i ≠ 89 → i.val < 108 → s'.w i = st.w i) →
      Fr P PreW s0 s' → Fw P.x P.W P.S q s' Q (c - 40 * opCost P.W P.S))
    (hc : 40 * opCost P.W P.S ≤ c) : Fw P.x P.W P.S (.seq (blkAddr 89 71 85) q) st Q c := by
  obtain ⟨-, -, -, -, -, hLSl, hSBl, -⟩ := F.lay
  have e := ectx_fr h preW_ctx e0 fr
  refine Fw.specB (F.blkAddr 89 71 85 (by decide) (by decide) (by decide) (by decide))
    ⟨e.bound, by rw [e.w20, e.w17, e.dlen]; exact hLSl, by rw [e.w20, e.w66, e.dlen]; exact hSBl,
      by rw [e.dlen]; exact h.len_lt, ha⟩ (40 * opCost P.W P.S) le_rfl ?_ hc
  rintro s' ⟨h89, hk, hdi, -, hs, hb⟩
  refine k s' h89 hk (fr.trans (show Fr P (fun i : Wd => i.val = 89 ∨ 108 ≤ i.val) st s' from
    ⟨fun i hi => hk i (fun e' => hi (by subst e'; simp)) (by omega), hdi, hs, hb⟩)
    (fun _ h => h) (fun i h => by simp only [PreW]; omega))
def lbody (ds : Descs) : Prog := seqs [.op (.copy 40 70), .op (.copy 41 76), .op (.copy 42 84), ds.ed,
    .op (.copy 85 43), .op (.copy 86 44), .op (.copy 87 45),
    .op (.copy 40 71), .op (.copy 41 85), ds.nd, .op (.copy 88 43), blkAddr 89 71 85,
    .ite 79 vecEdge itemEdge, .op (.inc 84), .op (.lt 93 84 80)]
def bodyCost (P : EP) : ℕ := 2 * P.cD + 51 * opCost P.W P.S + ctlCost + edgeK P
theorem body_fw (h : EHyp P) (F : DFacts P) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (s0 : St) (e0 : ECtx P s0) (n0 : NodeW P ℓ i s0) (st : St)
    (I : LInv P ℓ i s0 st)
    (hodd : st.w 93 % 2 = 1) :
    Fw P.x P.W P.S (lbody P.ds) st
      (fun s' => LInv P ℓ i s0 s' ∧ P.C.fanin ℓ i - s'.w 84 < P.C.fanin ℓ i - st.w 84)
      (bodyCost P) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  obtain ⟨e, fr, hk84, h93, acc⟩ := I
  obtain ⟨n70, n71, n76, n79, n80, -⟩ := n0
  obtain ⟨-, -, hwf⟩ := h.wf ℓ h1 hℓ i hi
  have hkf : st.w 84 < P.C.fanin ℓ i := by
    by_contra hh; rw [if_neg hh] at h93; omega
  obtain ⟨hsrc, -⟩ := hwf (st.w 84) hkf
  have hℓ' : ℓ - 1 ≤ P.C.depth := by omega
  have v70 : st.w 70 = ℓ := (fr.1 70 (by decide)).trans n70
  have v71 : st.w 71 = ℓ - 1 := (fr.1 71 (by decide)).trans n71
  have v76 : st.w 76 = i := (fr.1 76 (by decide)).trans n76
  have v79 : st.w 79 = (P.C.vec ℓ i).toNat := (fr.1 79 (by decide)).trans n79
  have v80 : st.w 80 = P.C.fanin ℓ i := (fr.1 80 (by decide)).trans n80
  have hfW : P.C.fanin ℓ i < 2 ^ P.W := v80 ▸ e.bound 80
  unfold lbody bodyCost
  refine Fw.opF (.copy 40 70) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl PreW st e.bound)
    (fun s1 hs1 f1 => ?_) (by omega)
  refine Fw.opF (.copy 41 76) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  refine Fw.opF (.copy 42 84) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f2 (fun s3 hs3 f3 => ?_) (by omega)
  have a40 : s3.w 40 = ℓ := by rw [hs3, hs2, hs1]; simp [Op.apply, v70]
  have a41 : s3.w 41 = i := by rw [hs3, hs2]; simp [Op.apply, hs1, v76]
  have a42 : s3.w 42 = st.w 84 := by rw [hs3]; simp [Op.apply, hs2, hs1]
  refine Fw.descF h h.dEdge e f3 ⟨by rw [a40]; omega, by rw [a40]; exact hℓ,
    by rw [a40, a41]; exact hi, by rw [a40, a41, a42]; exact hkf⟩ (fun s4 p4 k4 f4 => ?_)
    (by omega)
  rw [a40, a41, a42] at p4
  obtain ⟨b43, b44, b45⟩ := p4
  refine Fw.opF (.copy 85 43) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f4 (fun s5 hs5 f5 => ?_) (by omega)
  refine Fw.opF (.copy 86 44) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f5 (fun s6 hs6 f6 => ?_) (by omega)
  refine Fw.opF (.copy 87 45) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f6 (fun s7 hs7 f7 => ?_) (by omega)
  refine Fw.opF (.copy 40 71) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f7 (fun s8 hs8 f8 => ?_) (by omega)
  refine Fw.opF (.copy 41 85) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f8 (fun s9 hs9 f9 => ?_) (by omega)
  have c85 : s9.w 85 = P.C.src ℓ i (st.w 84) := by
    rw [hs9, hs8, hs7, hs6, hs5]; simp [Op.apply, b43]
  have c86 : s9.w 86 = selCode (P.C.sel ℓ i (st.w 84)) := by
    rw [hs9, hs8, hs7, hs6, hs5]; simp [Op.apply, b44]
  have c87 : s9.w 87 = selLane (P.C.sel ℓ i (st.w 84)) := by
    rw [hs9, hs8, hs7, hs6, hs5]; simp [Op.apply, b45]
  have c40 : s9.w 40 = ℓ - 1 := by
    rw [hs9, hs8]; simp [Op.apply]; rw [f7.1 71 (by decide), v71]
  have c41 : s9.w 41 = P.C.src ℓ i (st.w 84) := by
    rw [hs9]; simp [Op.apply]; rw [hs8]; simp [Op.apply, hs7, hs6, hs5, b43]
  refine Fw.descF h h.dNode e f9 ⟨by rw [c40]; omega, by rw [c40, c41]; exact hsrc⟩
    (fun s10 p10 k10 f10 => ?_) (by omega)
  rw [c40, c41] at p10
  have b88 := p10.1
  refine Fw.opF (.copy 88 43) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f10 (fun s11 hs11 f11 => ?_) (by omega)
  have d85 : s11.w 85 = P.C.src ℓ i (st.w 84) := by
    rw [hs11]; simp [Op.apply]; rw [k10 85 (by decide), c85]
  have d86 : s11.w 86 = selCode (P.C.sel ℓ i (st.w 84)) := by
    rw [hs11]; simp [Op.apply]; rw [k10 86 (by decide), c86]
  have d87 : s11.w 87 = selLane (P.C.sel ℓ i (st.w 84)) := by
    rw [hs11]; simp [Op.apply]; rw [k10 87 (by decide), c87]
  have d88 : s11.w 88 = (P.C.vec (ℓ - 1) (P.C.src ℓ i (st.w 84))).toNat := by
    rw [hs11]; simp [Op.apply, b88]
  have d71 : s11.w 71 = ℓ - 1 := by rw [f11.1 71 (by decide), v71]
  have e11 : ECtx P s11 := ectx_fr h preW_ctx e f11
  have hblk : s11.w 67 + (s11.w 71 * 2 ^ s11.w 17 + s11.w 85) * 2 ^ s11.w 66 =
      P.lay.blk (ℓ - 1) (P.C.src ℓ i (st.w 84)) := by
    rw [e11.w67, d71, e11.w17, d85, e11.w66, blk_eq]
  have hbl := blk_kappa h F (ℓ - 1) _ hℓ' hsrc
  refine Fw.blkF h F e f11 (by rw [hblk]; omega) (fun s12 h89 k12 f12 => ?_) (by omega)
  rw [hblk] at h89
  have e12 : ECtx P s12 := ectx_fr h preW_ctx e f12
  have g86 : s12.w 86 = selCode (P.C.sel ℓ i (st.w 84)) := by rw [k12 86 (by decide) (by decide), d86]
  have g87 : s12.w 87 = selLane (P.C.sel ℓ i (st.w 84)) := by rw [k12 87 (by decide) (by decide), d87]
  have g88 : s12.w 88 = (P.C.vec (ℓ - 1) (P.C.src ℓ i (st.w 84))).toNat := by
    rw [k12 88 (by decide) (by decide), d88]
  have g79 : s12.w 79 = (P.C.vec ℓ i).toNat := by rw [f12.1 79 (by decide), v79]
  have g90 : s12.w 90 = st.w 90 := f12.1 90 (by decide)
  have g91 : s12.w 91 = st.w 91 := f12.1 91 (by decide)
  have gd : s12.dirty = s0.dirty := f12.2.1.trans fr.2.1
  refine Fw.seqB (edgeK P + ctlCost) (Fw.mono (Q := fun s13 => Fr P EdgeW s12 s13 ∧ ECtx P s13 ∧
    AccInv P s0.dirty ℓ i (st.w 84 + 1) s13) (Fw.ite (c := edgeK P) ?_ ?_) ?_ le_rfl) (by omega)
  · 
    intro hv
    have hvt : P.C.vec ℓ i = true := by
      rw [g79] at hv; cases hh : P.C.vec ℓ i <;> simp_all
    refine Fw.mono (vecEdge_fw h F ℓ i (st.w 84) h1 hℓ hi hkf s12 e12 g88 g86 g87 h89)
      (fun s13 ⟨a, b, fE, e13⟩ => ⟨fE, e13, fun hv' => by simp [hvt] at hv', fun _ => ?_⟩) le_rfl
    obtain ⟨acc0, acc1⟩ := acc.2 hvt
    refine ⟨fun t ht => ?_, fun hG t ht => ?_⟩
    · rw [a t ht, g90, acc0 t ht, gd, Racc_succ, acc_step0]
    · obtain ⟨hG0, hG1⟩ := GoodK_succ hG
      rw [b hG1 t ht, g90, g91, acc0 t ht, acc1 hG0 t ht, gd, Racc_succ, acc_step]
  · 
    intro hv
    have hvf : P.C.vec ℓ i = false := by
      rw [g79] at hv; cases hh : P.C.vec ℓ i <;> simp_all
    refine Fw.mono (itemEdge_fw h F ℓ i (st.w 84) h1 hℓ hi hkf hvf s12 e12 g88 g86 g87 h89)
      (fun s13 ⟨a, fE, e13⟩ => ⟨fE, e13, fun _ => ?_, fun hv' => by simp [hvf] at hv'⟩) le_rfl
    rw [a, g90, acc.1 hvf, gd, Racc_succ, Nat.mod_add_mod]
    rfl
  · rintro s13 ⟨fE, e13, acc13⟩
    have F13 : Fr P LoopW s0 s13 := (fr.trans f12 (fun _ h => h) (fun i h => by
      simp only [PreW] at h; simp only [LoopW]; omega)).trans fE (fun _ h => h) (fun i h => by
      simp only [EdgeW] at h; simp only [LoopW]; omega)
    have m84 : s13.w 84 = st.w 84 := by rw [fE.1 84 (by decide), f12.1 84 (by decide)]
    have m80 : s13.w 80 = P.C.fanin ℓ i := by rw [F13.1 80 (by decide), n80]
    refine Fw.opF (.inc 84) trivial hW1 (by ((intro d hd; cases hd <;> decide))) F13 (fun s14 hs14 f14 => ?_) (by omega)
    refine Fw.opFL (.lt 93 84 80) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f14 (fun s15 hs15 f15 => ?_) (by omega)
    have r84 : s15.w 84 = st.w 84 + 1 := by
      rw [hs15, hs14]; simp [Op.apply, m84]; exact Nat.mod_eq_of_lt (by omega)
    have r93 : s15.w 93 = if st.w 84 + 1 < P.C.fanin ℓ i then 1 else 0 := by
      rw [hs15, hs14]; simp [Op.apply, m84, m80]; rw [Nat.mod_eq_of_lt (by omega)]
    have r90 : s15.w 90 = s13.w 90 := by rw [hs15, hs14]; simp [Op.apply]
    have r91 : s15.w 91 = s13.w 91 := by rw [hs15, hs14]; simp [Op.apply]
    refine ⟨⟨ectx_fr h loopW_ctx e0 f15, f15, by rw [r84]; omega, by rw [r84, r93], ?_⟩,
      by rw [r84]; omega⟩
    rw [r84]
    obtain ⟨c1, c2⟩ := acc13
    exact ⟨fun hv => by rw [r90]; exact c1 hv, fun hv => by rw [r90, r91]; exact c2 hv⟩
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
namespace DX
variable {P : EP}
abbrev KeepI (i : Wd) : Prop :=
  i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 84) ∨ i.val = 92 ∨ i.val = 103 ∨ i.val = 104 ∨
    i.val = 107
theorem out_nonneg (F : DFacts P) (Dt : List Bool) (ℓ j s : ℕ) : 0 ≤ P.dec Dt (.out ℓ j s) := by
  cases hv : P.C.vec ℓ j
  · exact (F.deci Dt ℓ j s hv).1
  · exact (F.decv Dt ℓ j s hv).1
theorem edgeReg_nonneg (F : DFacts P) (Dt : List Bool) (ℓ j : ℕ) (sl : Sel) (s : ℕ) :
    0 ≤ P.C.edgeReg (toRegs P.C (P.dec Dt)) ℓ j sl s := by
  unfold VC.edgeReg
  cases sl with
  | al => simp only [toRegs_out]; split_ifs <;> exact out_nonneg F _ _ _ _
  | sum =>
    simp only [toRegs_out]; split_ifs
    · exact Finset.sum_nonneg (fun t _ => out_nonneg F _ _ _ _)
    · exact out_nonneg F _ _ _ _
  | lane t => simp only [toRegs_out]; exact out_nonneg F _ _ _ _
theorem idx_eq (F : DFacts P) (Dt : List Bool) (ℓ i t : ℕ) :
    P.C.idx (toRegs P.C (P.dec Dt)) ℓ i t = Racc P Dt ℓ i (P.C.fanin ℓ i) t % P.C.md ℓ i := by
  have hr : P.C.rcount (toRegs P.C (P.dec Dt)) ℓ i t = (Racc P Dt ℓ i (P.C.fanin ℓ i) t : ℤ) := by
    unfold VC.rcount Racc Ev
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.toNat_of_nonneg (edgeReg_nonneg F _ _ _ _ _)]
  unfold VC.idx
  rw [hr, ← Int.natCast_mod, Int.toNat_natCast]
theorem md_pow (h : EHyp P) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ) :
    ∃ m, m ≤ P.W ∧ P.C.md ℓ i = 2 ^ m :=
  (Nat.dvd_prime_pow Nat.prime_two).mp (h.md_dvdW ℓ i h1 hℓ hi)
theorem vmask (md R : ℕ) (b0 b1 : Bool) (hmd : md = 1 ∨ md = 2 ∨ md = 4)
    (h0 : b0 = decide (R % 2 = 1)) (h1 : md = 4 → b1 = decide (R / 2 % 2 = 1)) :
    (b0 && decide (1 < md)).toNat + 2 * (b1 && decide (md / 2 / 2 ≠ 0)).toNat = R % md := by
  rcases hmd with rfl | rfl | rfl
  · simp [Nat.mod_one]
  · subst h0; by_cases p0 : R % 2 = 1 <;> simp [p0] <;> omega
  · subst h0; rw [h1 rfl]
    by_cases p0 : R % 2 = 1 <;> by_cases p1 : R / 2 % 2 = 1 <;> simp [p0, p1] <;> omega
theorem testBit_and_bcv (W a b t : ℕ) (ht : t < W) :
    (a &&& bcv W b).testBit t = (a.testBit t && decide (b ≠ 0)) := by
  rw [Nat.testBit_and, bcv_testBit _ _ _ ht]
def ciCost (P : EP) : ℕ := 2 * P.cD + 1000 * (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC
theorem ci_cost (P : EP) (hκ : 1 ≤ P.κ) (f : ℕ) :
    4 * opCost P.W P.S + (f + 1) * (bodyCost P + ctlCost) + (ctlCost + 10 * opCost P.W P.S) ≤
      (f + 1) * ciCost P := by
  set L2 := (Nat.log 2 P.W + 2) ^ 2 with hL2
  have h4 : 4 ≤ L2 := by
    have := Nat.pow_le_pow_left (by omega : 2 ≤ Nat.log 2 P.W + 2) 2
    simpa using this
  set K1 := P.κ + 1 with hK1
  set Y := K1 * L2 * P.stepC with hY
  have hst : P.stepC = opCost P.W P.S + ctlCost := rfl
  have hE : edgeK P = 100 * P.stepC + 100 * Y + 20 * (K1 * P.stepC) := by
    unfold edgeK popCost; rw [← hst, hY]; ring
  have hC : ciCost P = 2 * P.cD + 1000 * Y := by unfold ciCost; rw [hY]; ring
  have hF2 : 4 * (K1 * P.stepC) ≤ Y := by
    rw [hY, show K1 * L2 * P.stepC = L2 * (K1 * P.stepC) by ring]
    exact Nat.mul_le_mul_right _ h4
  have hF3 : 2 * P.stepC ≤ K1 * P.stepC := Nat.mul_le_mul_right _ (by omega)
  have hA : bodyCost P + ctlCost + 4 * Y ≤ ciCost P := by
    unfold bodyCost; rw [hE, hC]; unfold ctlCost at *; omega
  have hB : bodyCost P + ctlCost + 4 * Y ≤ ciCost P := hA
  calc 4 * opCost P.W P.S + (f + 1) * (bodyCost P + ctlCost) + (ctlCost + 10 * opCost P.W P.S)
      ≤ (f + 1) * (bodyCost P + ctlCost) + 4 * Y := by unfold ctlCost at *; omega
    _ ≤ (f + 1) * (bodyCost P + ctlCost) + (f + 1) * (4 * Y) := by
      have := Nat.le_mul_of_pos_left (4 * Y) (show 0 < f + 1 by omega); omega
    _ = (f + 1) * (bodyCost P + ctlCost + 4 * Y) := by ring
    _ ≤ (f + 1) * ciCost P := Nat.mul_le_mul_left _ hB
theorem computeIdx_fw (h : EHyp P) (F : DFacts P) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (st : St) (e : ECtx P st) (n : NodeW P ℓ i st) :
    Fw P.x P.W P.S (computeIdx P.ds) st
      (fun st' => IdxW P (P.dec st.dirty) ℓ i st' ∧ st'.dirty = st.dirty ∧ ECtx P st' ∧
        (∀ j : Wd, KeepI j → st'.w j = st.w j) ∧ st'.stk = st.stk)
      ((P.C.fanin ℓ i + 1) * ciCost P) := by
  obtain ⟨hW1, -, -, -⟩ := F.lay
  have n' := n
  obtain ⟨n70, n71, n76, n79, n80, n81, -, -, n103, -⟩ := n'
  obtain ⟨hmd0, -, -⟩ := h.wf ℓ h1 hℓ i hi
  have hfW : P.C.fanin ℓ i < 2 ^ P.W := n80 ▸ e.bound 80
  have hcost := ci_cost P h.κ_le.1 (P.C.fanin ℓ i)
  unfold computeIdx
  refine Fw.mono (c := 4 * opCost P.W P.S + (P.C.fanin ℓ i + 1) * (bodyCost P + ctlCost) +
    (ctlCost + 10 * opCost P.W P.S)) ?_ (fun _ h => h) hcost
  refine Fw.opF (.zero 90) trivial hW1 (by ((intro d hd; cases hd <;> decide))) (Fr.refl LoopW st e.bound)
    (fun s1 hs1 f1 => ?_) (by omega)
  refine Fw.opF (.zero 91) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f1 (fun s2 hs2 f2 => ?_) (by omega)
  refine Fw.opF (.zero 84) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f2 (fun s3 hs3 f3 => ?_) (by omega)
  refine Fw.opF (.lt 93 84 80) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f3 (fun s4 hs4 f4 => ?_) (by omega)
  have I4 : LInv P ℓ i st s4 := by
    have a84 : s4.w 84 = 0 := by rw [hs4, hs3]; simp [Op.apply]
    have a93 : s4.w 93 = if 0 < P.C.fanin ℓ i then 1 else 0 := by
      rw [hs4, hs3]; simp [Op.apply, hs2, hs1, n80]
    have a90 : s4.w 90 = 0 := by rw [hs4, hs3, hs2, hs1]; simp [Op.apply]
    have a91 : s4.w 91 = 0 := by rw [hs4, hs3, hs2]; simp [Op.apply]
    refine ⟨ectx_fr h loopW_ctx e f4, f4, by omega, by rw [a84, a93], ?_⟩
    rw [a84]
    refine ⟨fun _ => by rw [a90]; simp [Racc], fun _ => ⟨fun t _ => ?_, fun _ t _ => ?_⟩⟩
    · rw [a90]; simp [Racc]
    · rw [a91]; simp [Racc]
  refine Fw.seqB ((P.C.fanin ℓ i + 1) * (bodyCost P + ctlCost)) (Fw.mono
    (Fw.loop (x := P.x) (W := P.W) (S := P.S) (k := 93) (p := lbody P.ds) (LInv P ℓ i st)
      (fun s => P.C.fanin ℓ i - s.w 84) (bodyCost P)
      (fun s I hodd => body_fw h F ℓ i h1 hℓ hi st e n s I hodd) s4 I4) (fun s5 hI5 => ?_) ?_)
    (by omega)
  rotate_left
  · rw [show s4.w 84 = 0 by rw [hs4, hs3]; simp [Op.apply]]; simp
  obtain ⟨⟨e5, f5, hk5, h935, acc5⟩, hev⟩ := hI5
  have k5 : s5.w 84 = P.C.fanin ℓ i := by
    by_contra hh; rw [if_pos (by omega)] at h935; omega
  rw [k5] at acc5
  have m79 : s5.w 79 = (P.C.vec ℓ i).toNat := by rw [f5.1 79 (by decide), n79]
  have m81 : s5.w 81 = P.C.md ℓ i := by rw [f5.1 81 (by decide), n81]
  have m103 : s5.w 103 = P.C.md ℓ i - 1 := by rw [f5.1 103 (by decide), n103]
  have m107 : s5.w 107 = 1 := e5.w107
  have hK : ∀ (s' : St), Fr P LoopW st s' → (∀ j : Wd, KeepI j → s'.w j = st.w j) := by
    intro s' fr j hj; exact fr.1 j (by simp only [LoopW]; simp only [KeepI] at hj; omega)
  obtain ⟨m, hmW, hmd⟩ := md_pow h ℓ i h1 hℓ hi
  refine Fw.mono (c := 10 * opCost P.W P.S + ctlCost) (Fw.ite (c := 10 * opCost P.W P.S) ?_ ?_)
    (fun _ h => h) (by omega)
  · 
    intro hv
    have hvt : P.C.vec ℓ i = true := by rw [m79] at hv; cases hh : P.C.vec ℓ i <;> simp_all
    have hm4 := h.vec_md ℓ i h1 hℓ hi hvt
    refine Fw.opF (.lt 99 107 81) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f5 (fun s6 hs6 f6 => ?_) (by omega)
    refine Fw.bcF 100 99 hW1 (by decide) f6 (fun s7 h7 k7 _ f7 => ?_) (by omega)
    refine Fw.opF (.band 90 90 100) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f7 (fun s8 hs8 f8 => ?_) (by omega)
    refine Fw.opF (.shr 99 81) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f8 (fun s9 hs9 f9 => ?_) (by omega)
    refine Fw.opF (.shr 99 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f9 (fun s10 hs10 f10 => ?_) (by omega)
    refine Fw.opF (.nez 99 99) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f10 (fun s11 hs11 f11 => ?_) (by omega)
    refine Fw.bcF 100 99 hW1 (by decide) f11 (fun s12 h12 k12 _ f12 => ?_) (by omega)
    refine Fw.opFL (.band 91 91 100) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f12 (fun s13 hs13 f13 => ?_) (by omega)
    have w6 : s6.w 99 = if 1 < P.C.md ℓ i then 1 else 0 := by
      rw [hs6]; simp [Op.apply, m107, m81]
    have w8 : s8.w 90 = s5.w 90 &&& bcv P.W (if 1 < P.C.md ℓ i then 1 else 0) := by
      rw [hs8]; simp [Op.apply, h7, w6, k7 90 (by decide)]
      rw [hs6]; simp [Op.apply]
    have w11 : s11.w 99 = if P.C.md ℓ i / 2 / 2 = 0 then 0 else 1 := by
      rw [hs11, hs10, hs9]; simp [Op.apply, hs8, k7 81 (by decide), hs6, m81]
    have w13a : s13.w 90 = s5.w 90 &&& bcv P.W (if 1 < P.C.md ℓ i then 1 else 0) := by
      rw [hs13]; simp [Op.apply, k12 90 (by decide), hs11, hs10, hs9, w8]
    have w13b : s13.w 91 = s5.w 91 &&& bcv P.W (if P.C.md ℓ i / 2 / 2 = 0 then 0 else 1) := by
      rw [hs13]; simp [Op.apply, h12, w11, k12 91 (by decide), hs11, hs10, hs9, hs8,
        k7 91 (by decide), k7 81 (by decide), hs6, m81]
    refine ⟨?_, f13.2.1, ectx_fr h loopW_ctx e f13, hK s13 f13, f13.2.2.1⟩
    simp only [IdxW, hvt, if_true]
    intro t ht
    rw [w13a, w13b, testBit_and_bcv _ _ _ _ ht, testBit_and_bcv _ _ _ _ ht, idx_eq F]
    obtain ⟨acc0, acc1⟩ := acc5.2 hvt
    have hmd3 : P.C.md ℓ i = 1 ∨ P.C.md ℓ i = 2 ∨ P.C.md ℓ i = 4 := by
      rw [hmd] at hm4 ⊢
      have : m ≤ 2 := by
        by_contra hh
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 3 ≤ m by omega)
        omega
      interval_cases m <;> simp
    have key := vmask (P.C.md ℓ i) (Racc P st.dirty ℓ i (P.C.fanin ℓ i) t)
      ((s5.w 90).testBit t) ((s5.w 91).testBit t) hmd3 (acc0 t ht) (fun h4 => acc1 ?_ t ht)
    · rw [← key]
      congr 2
      · by_cases hh : 1 < P.C.md ℓ i <;> simp [hh]
      · by_cases hh : P.C.md ℓ i / 2 / 2 = 0 <;> simp [hh]
    · 
      by_cases hv2 : ∃ k, k < P.C.fanin ℓ i ∧ P.C.vec (ℓ - 1) (P.C.src ℓ i k) = true
      · obtain ⟨k, hk, hvk⟩ := hv2
        have hd := h.md_dvdV ℓ i k h1 hℓ hi hk hvk
        rw [h4] at hd
        left
        by_contra hh
        have : P.κ ≤ 1 := by omega
        have : 2 ^ P.κ ≤ 2 := by
          calc 2 ^ P.κ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
            _ = 2 := by norm_num
        have := Nat.le_of_dvd (by positivity) hd
        omega
      · right
        intro k hk
        by_contra hh
        exact hv2 ⟨k, hk, by simpa using hh⟩
  · 
    intro hv
    have hvf : P.C.vec ℓ i = false := by rw [m79] at hv; cases hh : P.C.vec ℓ i <;> simp_all
    refine Fw.opFL (.band 90 90 103) trivial hW1 (by ((intro d hd; cases hd <;> decide))) f5 (fun s6 hs6 f6 => ?_) (by omega)
    refine ⟨?_, f6.2.1, ectx_fr h loopW_ctx e f6, hK s6 f6, f6.2.2.1⟩
    simp only [IdxW, hvf, if_false, Bool.false_eq_true]
    rw [hs6]
    simp only [Op.apply, set_w', if_true]
    rw [acc5.1 hvf, m103, idx_eq F, hmd, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hmW)]
end DX
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
theorem dfx_plane (h : EHyp P) (Dt : List Bool) (hl : Dt.length = P.len) (ℓ j p : ℕ)
    (hℓ : ℓ ≤ P.C.depth) (hj : j < P.C.size ℓ) (hv : P.C.vec ℓ j = true) (hp : p < P.κ) :
    rdBits Dt (P.lay.blk ℓ j + p * 2 ^ P.WB) P.W =
      DX.bitsum P.W (fun s => (P.dec Dt (.out ℓ j s)).toNat.testBit p) := by
  have := vec_read P h ℓ j 0 p hℓ hj hv (Or.inl rfl) hp Dt hl
  rw [DX.slot_eq] at this
  simp only [zero_mul, zero_add] at this
  rw [this]
  unfold DX.bitsum
  apply Finset.sum_congr rfl
  intro s _
  simp [vecName]
theorem dfx_vec (Dt : List Bool) (ℓ j s : ℕ) (hv : P.C.vec ℓ j = true) :
    0 ≤ P.dec Dt (.out ℓ j s) ∧ P.dec Dt (.out ℓ j s) < 2 ^ P.κ := by
  have := dec_canon P Dt (.out ℓ j s)
  simp only [modOf, hv, if_true] at this
  exact_mod_cast this
theorem dfx_item (Dt : List Bool) (ℓ j s : ℕ) (hv : P.C.vec ℓ j = false) :
    0 ≤ P.dec Dt (.out ℓ j s) ∧ P.dec Dt (.out ℓ j s) < 2 ^ P.W := by
  have := dec_canon P Dt (.out ℓ j s)
  simp only [modOf, hv] at this
  exact_mod_cast this
theorem dfx_src_item (h : EHyp P) (Dt : List Bool) (hl : Dt.length = P.len) (ℓ j : ℕ)
    (hℓ : ℓ ≤ P.C.depth) (hj : j < P.C.size ℓ) (hv : P.C.vec ℓ j = false) :
    rdBits Dt (P.lay.blk ℓ j) P.W = (P.dec Dt (.out ℓ j 0)).toNat := by
  have hs : Slot P.C P.lay ℓ j 0 := by simp [Slot, hv]
  have := item_read P h ℓ j 0 hℓ hj hv hs Dt hl
  rw [DX.slot_eq] at this
  simp only [zero_mul, add_zero] at this
  simp only [itemName, if_true] at this
  have h0 := (dfx_item P Dt ℓ j 0 hv).1
  omega
theorem dfacts (h : EHyp P) : DX.DFacts P := by
  obtain ⟨hW1, -, -, -, hκK, -, hLS, hSB, hWB, hLSl, hSBl, hb3, -⟩ := lay_bounds P h
  exact
  { shrV := fun d a k hd ha hk => shrV_spec P.x P.W P.S d a k hd ha hk
    shlV := fun d a k hd ha hk => shlV_spec P.x P.W P.S d a k hd ha hk
    popc := fun d a hd hd' ha ha' => popc_spec P.x P.W P.S d a hd hd' ha ha'
    blkAddr := fun d lw iw hd hlw hiw hne => blkAddr_spec P.x P.W P.S d lw iw hd hlw hiw hne
    bcast := fun d b => bcast_spec P.x P.W P.S d b
    lay := ⟨hW1, hWB, hb3, hLS, hSB, hLSl, hSBl, hκK⟩
    blk := blk_lt P h
    plane := dfx_plane P h
    item := dfx_src_item P h
    decv := dfx_vec P
    deci := dfx_item P }
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
def KeepIdx (i : Wd) : Prop :=
  i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 84) ∨ i.val = 92 ∨ i.val = 103 ∨ i.val = 104 ∨
    i.val = 107
def edgeCost : ℕ := 2 * P.cD + 1000 * (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC
theorem computeIdx_spec (h : EHyp P) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) :
    Spec P.x P.W P.S (computeIdx P.ds)
      (fun st => ECtx P st ∧ NodeW P ℓ i st)
      (fun st st' => IdxW P (P.dec st.dirty) ℓ i st' ∧ st'.dirty = st.dirty ∧ ECtx P st' ∧
        Keep KeepIdx st st' ∧ st'.stk = st.stk)
      (fun _ => (P.C.fanin ℓ i + 1) * edgeCost P) := by
  intro st ⟨e, n⟩
  obtain ⟨st', c, hr, ⟨hI, hd, he, hk, hs⟩, hc⟩ :=
    DX.computeIdx_fw h (dfacts P h) ℓ i h1 hℓ hi st e n
  exact ⟨st', c, hr, ⟨hI, hd, he, fun j hj => hk j hj, hs⟩, hc⟩
end EV
end CS494S
end


