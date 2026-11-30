-- Prove2me | Definitions.hex_46.hex_ae.Def_CS494X_EVi
-- name    : CS494X_EVi
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:26:20.31928+00:00
-- url     : https://prove2.me/theorems/46ae3a7d-759d-50b2-a6e3-54f2b4170b18
-- title:
--   Catalytic sorting machine library, part EVi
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

import Definitions.hex_d9.hex_cc.Def_CS494X_EVh
import Definitions.hex_2c.hex_43.Def_CS494X_EVc
import Definitions.hex_e7.hex_72.Def_CS494X_EVf

section
set_option autoImplicit false
namespace CS494S
namespace EV
theorem e2_set_w (st : St) (d i : Wd) (v : ℕ) :
    (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem e2_set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem e2_set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
@[simp] theorem e2_set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
section
variable {x : List Bool} {W S : ℕ}
theorem e2_loopPot {k : Wd} {P : Prog} {pre : St → Prop} {Inv : St → St → Prop}
    (Φ : St → St → ℕ) (hinit : ∀ st, pre st → Inv st st)
    (hbody : ∀ st0, pre st0 → ∀ st, Inv st0 st → st.w k % 2 = 1 →
      ∃ st' c, Run x W S P st st' c ∧ Inv st0 st' ∧ c + ctlCost + Φ st0 st' ≤ Φ st0 st) :
    Spec x W S (.loop k P) pre (fun st0 st' => Inv st0 st' ∧ st'.w k % 2 = 0)
      (fun st0 => Φ st0 st0 + ctlCost) := by
  intro st0 h0
  suffices H : ∀ n, ∀ st, Inv st0 st → Φ st0 st ≤ n → ∃ st' c, Run x W S (.loop k P) st st' c ∧
      (Inv st0 st' ∧ st'.w k % 2 = 0) ∧ c ≤ Φ st0 st + ctlCost from
    H _ st0 (hinit st0 h0) le_rfl
  intro n
  induction n with
  | zero =>
    intro st hi hΦ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by omega⟩
    · obtain ⟨st1, c1, hr, hi1, hc⟩ := hbody st0 h0 st hi hb
      simp only [ctlCost] at hc; omega
  | succ n ih =>
    intro st hi hΦ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by omega⟩
    · obtain ⟨st1, c1, hr, hi1, hc⟩ := hbody st0 h0 st hi hb
      have hct : ctlCost = 100 := rfl
      obtain ⟨st2, c2, hr2, hp2, hc2⟩ := ih st1 hi1 (by omega)
      exact ⟨st2, c1 + c2 + ctlCost, Run.loopT hb hr hr2, hp2, by omega⟩
theorem e2_run_op (o : Op) (st : St) (h : o.Valid S st) :
    Run x W S (.op o) st (o.apply x W st) (opCost W S) := Run.op h
end
theorem ECtx.e2_mono {P : EP} (h : EHyp P) {st st' : St} (e : ECtx P st)
    (hk : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 107) → st'.w i = st.w i)
    (hl : st'.dirty.length = st.dirty.length) (hb : ∀ i, st'.w i < 2 ^ P.W) : ECtx P st' :=
  ⟨h.inv_stable st _ (fun i hi => hk i (Or.inl hi)) hl e.inv, hb, hl.trans e.dlen,
    (hk 16 (by decide)).trans e.w16, (hk 17 (by decide)).trans e.w17,
    (hk 18 (by decide)).trans e.w18, (hk 19 (by decide)).trans e.w19,
    (hk 20 (by decide)).trans e.w20, (hk 64 (by decide)).trans e.w64,
    (hk 65 (by decide)).trans e.w65, (hk 66 (by decide)).trans e.w66,
    (hk 67 (by decide)).trans e.w67, (hk 68 (by decide)).trans e.w68,
    (hk 69 (by decide)).trans e.w69, (hk 107 (by decide)).trans e.w107⟩
theorem ECtx.e2_setw {P : EP} (h : EHyp P) {st : St} (e : ECtx P st) (d : Wd) (hd : 40 ≤ d.val)
    (hd2 : ¬ (64 ≤ d.val ∧ d.val < 70)) (hd3 : d.val ≠ 107) (v : ℕ) (hv : v < 2 ^ P.W) :
    ECtx P (st.set d v) := by
  refine e.e2_mono h (fun i hi => ?_) rfl (fun i => ?_)
  · rw [e2_set_w, if_neg]; intro e'; subst e'; omega
  · rw [e2_set_w]; split_ifs
    · exact hv
    · exact e.bound i
theorem e2_packed_lt (b : ℕ → Bool) (n : ℕ) :
    ∑ s ∈ Finset.range n, (b s).toNat * 2 ^ s < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih2 =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (b n).toNat ≤ 1 := Bool.toNat_le _
    have h2 : (b n).toNat * 2 ^ n ≤ 2 ^ n := by
      simpa using Nat.mul_le_mul_right (2 ^ n) this
    omega
theorem e2_rdBits_lt (l : List Bool) (a K : ℕ) : rdBits l a K < 2 ^ K := by
  unfold rdBits; exact e2_packed_lt (fun j => l.getD (a + j) false) K
theorem e2_testBit_packed (b : ℕ → Bool) (n t : ℕ) :
    (∑ s ∈ Finset.range n, (b s).toNat * 2 ^ s).testBit t = (decide (t < n) && b t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : ∑ s ∈ Finset.range n, (b s).toNat * 2 ^ s < 2 ^ n := by
      clear ih
      induction n with
      | zero => simp
      | succ n ih2 =>
        rw [Finset.sum_range_succ, pow_succ]
        have : (b n).toNat ≤ 1 := Bool.toNat_le _
        have h2 : (b n).toNat * 2 ^ n ≤ 2 ^ n := by
          simpa using Nat.mul_le_mul_right (2 ^ n) this
        omega
    rw [Finset.sum_range_succ, Nat.add_comm, mul_comm,
      Nat.testBit_two_pow_mul_add _ hlt]
    split_ifs with h
    · rw [ih]; simp [h, show t < n + 1 by omega]
    · rcases Nat.lt_or_ge t (n + 1) with h2 | h2
      · have : t = n := by omega
        subst this
        cases b t <;> simp
      · have h3 : t - n ≠ 0 := by omega
        cases hb : b n <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
section
variable (C : VC) (iv : ℕ → ℕ → Bool)
theorem e2_inTo_succ (W κ : ℕ) (σ : ℤ) (m : ℕ) (μ0 μ μ' : MRegs)
    (h : MCong C W κ μ (inTo C iv σ m μ0))
    (hout : ∀ s, μ' (.out 0 m s) ≡ μ (.out 0 m s) + σ *
        (if C.Live 0 m s = true then (if iv m s then 1 else 0) else 0)
        [ZMOD (modOf C W κ (.out 0 m s) : ℤ)])
    (hoth : ∀ n, (∀ s, n ≠ .out 0 m s) → μ' n = μ n) :
    MCong C W κ μ' (inTo C iv σ (m + 1) μ0) := by
  intro n
  by_cases hn : ∃ s, n = .out 0 m s
  · obtain ⟨s, rfl⟩ := hn
    have h1 := h (.out 0 m s)
    have e1 : inTo C iv σ m μ0 (.out 0 m s) = μ0 (.out 0 m s) := by
      simp [inTo, MN.node]
    have e2 : inTo C iv σ (m + 1) μ0 (.out 0 m s) = μ0 (.out 0 m s) + σ *
        (if C.Live 0 m s = true then (if iv m s then 1 else 0) else 0) := by
      simp only [inTo, MN.node, true_and, Nat.lt_succ_self, if_true, mIn]
      split_ifs <;> simp_all
    rw [e1] at h1
    rw [e2]
    exact (hout s).trans (Int.ModEq.add_right _ h1)
  · push Not at hn
    rw [hoth n hn]
    have h1 := h n
    have e : inTo C iv σ (m + 1) μ0 n = inTo C iv σ m μ0 n := by
      unfold inTo
      by_cases hnd : n.node.1 = 0 ∧ n.node.2 < m
      · rw [if_pos hnd, if_pos ⟨hnd.1, by omega⟩]
      · rw [if_neg hnd]
        by_cases hnd2 : n.node.1 = 0 ∧ n.node.2 < m + 1
        · rw [if_pos hnd2]
          have hm : n.node.2 = m := by omega
          cases n with
          | out ℓ i s =>
            simp only [MN.node] at hnd2 hm
            exact absurd (by rw [hnd2.1, hm]) (hn s)
          | hv ℓ i v s => simp [mIn]
          | g ℓ i => simp [mIn]
        · rw [if_neg hnd2]
    rw [e]; exact h1
end
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
def e2_unitA : ℕ := (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC
theorem e2_opCost_le_unitA : opCost P.W P.S ≤ e2_unitA P ∧ ctlCost ≤ e2_unitA P ∧
    (P.κ + 1) * (Nat.log 2 P.W + 2) * P.stepC ≤ e2_unitA P := by
  have h1 : 1 ≤ (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs : opCost P.W P.S ≤ P.stepC ∧ ctlCost ≤ P.stepC := by
    unfold EP.stepC; omega
  have hA : P.stepC ≤ e2_unitA P := by
    unfold e2_unitA; exact Nat.le_mul_of_pos_left _ h1
  refine ⟨hs.1.trans hA, hs.2.trans hA, ?_⟩
  unfold e2_unitA
  apply Nat.mul_le_mul_right
  rw [pow_two, ← mul_assoc]
  exact Nat.le_mul_of_pos_right _ (by omega)
theorem e2_keep_set (st : St) (d i : Wd) (v : ℕ) (h : i ≠ d) : (st.set d v).w i = st.w i := by
  rw [e2_set_w, if_neg h]
theorem e2_idxW_congr {μ : MRegs} {ℓ i : ℕ} {st st' : St} (h90 : st'.w 90 = st.w 90)
    (h91 : st'.w 91 = st.w 91) (h : IdxW P μ ℓ i st) : IdxW P μ ℓ i st' := by
  unfold IdxW at *
  rw [h90, h91]; exact h
def E2KeepN (i : Wd) : Prop := i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 78) ∨ i.val = 107
theorem e2_processNode_run (h : EHyp P) (k : Kind) (pos : Bool) (ℓ m : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.C.depth) (hm : m < P.C.size ℓ) (st : St) (e : ECtx P st) (h70 : st.w 70 = ℓ)
    (h71 : st.w 71 = ℓ - 1) (h76 : st.w 76 = m) :
    ∃ st' c, Run P.x P.W P.S (processNode P.ds k pos) st st' c ∧
      P.cong (P.dec st'.dirty) (mnode P.C k pos ℓ m (P.dec st.dirty)) ∧
      P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ (∀ i, E2KeepN i → st'.w i = st.w i) ∧
      st'.stk = st.stk ∧
      c ≤ (P.C.fanin ℓ m + 1) * (3 * P.cD + 2100 * e2_unitA P) := by
  have hwf := h.wf ℓ h1 hℓ m hm
  have hb := e.bound
  obtain ⟨s1, hs1⟩ : ∃ s : St, s = st.set 40 (st.w 70) := ⟨_, rfl⟩
  have e1 : ECtx P s1 := hs1 ▸ e.e2_setw h 40 (by decide) (by decide) (by decide) _ (hb 70)
  obtain ⟨s2, hs2⟩ : ∃ s : St, s = s1.set 41 (s1.w 76) := ⟨_, rfl⟩
  have e2 : ECtx P s2 := hs2 ▸ e1.e2_setw h 41 (by decide) (by decide) (by decide) _ (e1.bound 76)
  have s2_40 : s2.w 40 = ℓ := by simp [hs2, hs1, e2_set_w, h70]
  have s2_41 : s2.w 41 = m := by simp [hs2, hs1, e2_set_w, h76]
  obtain ⟨s3, c3, r3, ⟨⟨hvec, hrest⟩, hk3, -, hd3, hstk3, hb3⟩, hc3⟩ :=
    h.dNode s2 ⟨e2.inv, ⟨by rw [s2_40]; exact hℓ, by rw [s2_40, s2_41]; exact hm⟩, e2.bound⟩
  rw [s2_40, s2_41] at hvec hrest
  obtain ⟨hfan, hmd, hex, hpol, hhp⟩ := hrest h1
  have e3 : ECtx P s3 := e2.e2_mono h (fun i hi => hk3 i (by omega)) (by rw [hd3]) hb3
  obtain ⟨s4, hs4⟩ : ∃ s : St, s = s3.set 79 (s3.w 43) := ⟨_, rfl⟩
  have e4 : ECtx P s4 := hs4 ▸ e3.e2_setw h 79 (by decide) (by decide) (by decide) _ (e3.bound 43)
  obtain ⟨s5, hs5⟩ : ∃ s : St, s = s4.set 80 (s4.w 44) := ⟨_, rfl⟩
  have e5 : ECtx P s5 := hs5 ▸ e4.e2_setw h 80 (by decide) (by decide) (by decide) _ (e4.bound 44)
  obtain ⟨s6, hs6⟩ : ∃ s : St, s = s5.set 81 (s5.w 45) := ⟨_, rfl⟩
  have e6 : ECtx P s6 := hs6 ▸ e5.e2_setw h 81 (by decide) (by decide) (by decide) _ (e5.bound 45)
  obtain ⟨s7, hs7⟩ : ∃ s : St, s = s6.set 82 (s6.w 46) := ⟨_, rfl⟩
  have e7 : ECtx P s7 := hs7 ▸ e6.e2_setw h 82 (by decide) (by decide) (by decide) _ (e6.bound 46)
  obtain ⟨s8, hs8⟩ : ∃ s : St, s = s7.set 83 (s7.w 47) := ⟨_, rfl⟩
  have e8 : ECtx P s8 := hs8 ▸ e7.e2_setw h 83 (by decide) (by decide) (by decide) _ (e7.bound 47)
  obtain ⟨s85, hs85⟩ : ∃ s : St, s = s8.set 104 (s8.w 48) := ⟨_, rfl⟩
  have e85 : ECtx P s85 := hs85 ▸ e8.e2_setw h 104 (by decide) (by decide) (by decide) _ (e8.bound 48)
  obtain ⟨s9, hs9⟩ : ∃ s : St, s = s85.set 103 (s85.w 81) := ⟨_, rfl⟩
  have e9 : ECtx P s9 := hs9 ▸ e85.e2_setw h 103 (by decide) (by decide) (by decide) _ (e85.bound 81)
  obtain ⟨s10, hs10⟩ : ∃ s : St, s = s9.set 103 ((s9.w 103 + (2 ^ P.W - 1)) % 2 ^ P.W) := ⟨_, rfl⟩
  have e10 : ECtx P s10 := hs10 ▸ e9.e2_setw h 103 (by decide) (by decide) (by decide)
    ((s9.w 103 + (2 ^ P.W - 1)) % 2 ^ P.W) (Nat.mod_lt _ (by positivity))
  have k3 : ∀ i : Wd, (i.val < 40 ∨ 64 ≤ i.val) → s3.w i = st.w i := by
    intro i hi
    rw [hk3 i (by omega), hs2, e2_keep_set, hs1, e2_keep_set]
    · intro he; subst he; simp at hi
    · intro he; subst he; simp at hi
  have hmd81 : s9.w 103 = P.C.md ℓ m := by
    simp [hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hmd]
  have hmdW : P.C.md ℓ m < 2 ^ P.W := by rw [← hmd]; exact hb3 45
  have s10_103 : s10.w 103 = P.C.md ℓ m - 1 := by
    rw [hs10, e2_set_w, if_pos rfl, hmd81]
    have : P.C.md ℓ m + (2 ^ P.W - 1) = (P.C.md ℓ m - 1) + 2 ^ P.W := by
      have := Nat.one_le_two_pow (n := P.W); omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have k10 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val ≠ 79 ∧ i.val ≠ 80 ∧ i.val ≠ 81 ∧
      i.val ≠ 82 ∧ i.val ≠ 83 ∧ i.val ≠ 103 ∧ i.val ≠ 104)) → s10.w i = st.w i := by
    intro i hi
    have n79 : i ≠ 79 := by intro he; subst he; simp at hi
    have n80 : i ≠ 80 := by intro he; subst he; simp at hi
    have n81 : i ≠ 81 := by intro he; subst he; simp at hi
    have n82 : i ≠ 82 := by intro he; subst he; simp at hi
    have n83 : i ≠ 83 := by intro he; subst he; simp at hi
    have n103 : i ≠ 103 := by intro he; subst he; simp at hi
    have n104 : i ≠ 104 := by intro he; subst he; simp at hi
    rw [hs10, e2_keep_set _ _ _ _ n103, hs9, e2_keep_set _ _ _ _ n103, hs85, e2_keep_set _ _ _ _ n104, hs8, e2_keep_set _ _ _ _ n83, hs7,
      e2_keep_set _ _ _ _ n82, hs6, e2_keep_set _ _ _ _ n81, hs5, e2_keep_set _ _ _ _ n80, hs4,
      e2_keep_set _ _ _ _ n79]
    exact k3 i (by omega)
  have nw10 : NodeW P ℓ m s10 := by
    refine ⟨(k10 70 (by decide)).trans h70, (k10 71 (by decide)).trans h71,
      (k10 76 (by decide)).trans h76, ?_, ?_, ?_, ?_, ?_, s10_103, ?_⟩
    · simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hvec]
    · simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hfan]
    · simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hmd]
    · simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hex]
    · simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hpol]
    · intro hvf
      simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, e2_set_w, hhp hvf]
  have d10 : s10.dirty = st.dirty := by simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, hd3, hs2, hs1]
  have stk10 : s10.stk = st.stk := by
    simp [hs10, hs9, hs85, hs8, hs7, hs6, hs5, hs4, hstk3, hs2, hs1]
  obtain ⟨s11, c11, r11, ⟨hidx, hd11, e11, hk11', hstk11⟩, hc11⟩ :=
    computeIdx_spec P h ℓ m h1 hℓ hm s10 ⟨e10, nw10⟩
  have hk11 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 84) ∨ i.val = 92 ∨ i.val = 103 ∨
      i.val = 104 ∨ i.val = 107) → s11.w i = s10.w i := hk11'
  obtain ⟨_, _, _, _, _, _, _, _, _, hLS, hSB, _, _⟩ := lay_bounds P h
  have hblk := blk_lt P h ℓ m hℓ hm
  have hlen := h.len_lt
  have w70_11 : s11.w 70 = ℓ := (hk11 70 (by decide)).trans nw10.1
  have w76_11 : s11.w 76 = m := (hk11 76 (by decide)).trans nw10.2.2.1
  have hblkv : s11.w 67 + (s11.w 70 * 2 ^ s11.w 17 + s11.w 76) * 2 ^ s11.w 66 =
      P.lay.blk ℓ m := by
    rw [e11.w67, e11.w17, e11.w66, w70_11, w76_11]; rfl
  obtain ⟨s12, c12, r12, ⟨h78, hk12, hd12, -, hstk12, hb12⟩, hc12⟩ :=
    blkAddr_spec P.x P.W P.S 78 70 76 (by decide) (by decide) (by decide) (by decide) s11
      ⟨e11.bound, by rw [e11.w20, e11.w17, e11.dlen]; exact hLS,
        by rw [e11.w20, e11.w66, e11.dlen]; exact hSB, by rw [e11.dlen]; exact hlen,
        by rw [hblkv]; exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hblk) hlen⟩
  rw [hblkv] at h78
  have k12 : ∀ i : Wd, i ≠ 78 → i.val < 108 → s12.w i = s11.w i := hk12
  have e12 : ECtx P s12 := e11.e2_mono h (fun (i : Wd) (hi : i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨
    i.val = 107) => k12 i (by intro he; subst he; simp at hi) (by omega)) (by rw [hd12]) hb12
  have nw12 : NodeW P ℓ m s12 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := nw10
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k12 70 (by decide) (by decide), hk11 70 (by decide), a1]
    · rw [k12 71 (by decide) (by decide), hk11 71 (by decide), a2]
    · rw [k12 76 (by decide) (by decide), hk11 76 (by decide), a3]
    · rw [k12 79 (by decide) (by decide), hk11 79 (by decide), a4]
    · rw [k12 80 (by decide) (by decide), hk11 80 (by decide), a5]
    · rw [k12 81 (by decide) (by decide), hk11 81 (by decide), a6]
    · rw [k12 82 (by decide) (by decide), hk11 82 (by decide), a7]
    · rw [k12 83 (by decide) (by decide), hk11 83 (by decide), a8]
    · rw [k12 103 (by decide) (by decide), hk11 103 (by decide), a9]
    · intro hvf; rw [k12 104 (by decide) (by decide), hk11 104 (by decide), a10 hvf]
  have idx12 : IdxW P (P.dec s12.dirty) ℓ m s12 := by
    rw [hd12, hd11]
    exact e2_idxW_congr P (k12 90 (by decide) (by decide)) (k12 91 (by decide) (by decide)) hidx
  obtain ⟨s13, c13, r13, ⟨hcg, hfr, e13, hk13', hstk13⟩, hc13⟩ :=
    action_spec P h k pos ℓ m h1 hℓ hm s12 ⟨e12, nw12, h78, idx12⟩
  have hk13 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 84) ∨ i.val = 92 ∨ i.val = 103 ∨
      i.val = 107) → s13.w i = s12.w i := hk13'
  have d12 : s12.dirty = st.dirty := by rw [hd12, hd11, d10]
  refine ⟨s13, opCost P.W P.S + (opCost P.W P.S + (c3 + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (c11 + (c12 + (c13))))))))))))), ?_, ?_, ?_, e13, ?_, ?_, ?_⟩
  · simp only [processNode, seqs]
    have q1 : Run P.x P.W P.S (.op (.copy 40 70)) st s1 (opCost P.W P.S) := by
      rw [hs1]; exact e2_run_op _ st trivial
    have q2 : Run P.x P.W P.S (.op (.copy 41 76)) s1 s2 (opCost P.W P.S) := by
      rw [hs2]; exact e2_run_op _ s1 trivial
    have q4 : Run P.x P.W P.S (.op (.copy 79 43)) s3 s4 (opCost P.W P.S) := by
      rw [hs4]; exact e2_run_op _ s3 trivial
    have q5 : Run P.x P.W P.S (.op (.copy 80 44)) s4 s5 (opCost P.W P.S) := by
      rw [hs5]; exact e2_run_op _ s4 trivial
    have q6 : Run P.x P.W P.S (.op (.copy 81 45)) s5 s6 (opCost P.W P.S) := by
      rw [hs6]; exact e2_run_op _ s5 trivial
    have q7 : Run P.x P.W P.S (.op (.copy 82 46)) s6 s7 (opCost P.W P.S) := by
      rw [hs7]; exact e2_run_op _ s6 trivial
    have q8 : Run P.x P.W P.S (.op (.copy 83 47)) s7 s8 (opCost P.W P.S) := by
      rw [hs8]; exact e2_run_op _ s7 trivial
    have q85 : Run P.x P.W P.S (.op (.copy 104 48)) s8 s85 (opCost P.W P.S) := by
      rw [hs85]; exact e2_run_op _ s8 trivial
    have q9 : Run P.x P.W P.S (.op (.copy 103 81)) s85 s9 (opCost P.W P.S) := by
      rw [hs9]; exact e2_run_op _ s85 trivial
    have q10 : Run P.x P.W P.S (.op (.dec 103)) s9 s10 (opCost P.W P.S) := by
      rw [hs10]; exact e2_run_op _ s9 trivial
    exact Run.seq q1 (Run.seq q2 (Run.seq r3 (Run.seq q4 (Run.seq q5 (Run.seq q6
      (Run.seq q7 (Run.seq q8 (Run.seq q85 (Run.seq q9 (Run.seq q10 (Run.seq r11 (Run.seq r12 r13))))))))))))
  · rw [← d12]; exact hcg
  · rw [← d12]; exact hfr
  · intro i hi
    unfold E2KeepN at hi
    rw [hk13 i (by omega), k12 i (by intro he; subst he; simp at hi) (by omega),
      hk11 i (by omega)]
    exact k10 i (by omega)
  · rw [hstk13, hstk12, hstk11, stk10]
  · obtain ⟨hA1, hA2, hA3⟩ := e2_opCost_le_unitA P
    have hE : edgeCost P = 2 * P.cD + 1000 * e2_unitA P := by unfold edgeCost e2_unitA; ring
    rw [hE] at hc11
    have hF : 1 ≤ P.C.fanin ℓ m + 1 := by omega
    simp only at hc3 hc11 hc12 hc13
    have h5 : P.cD + 1100 * e2_unitA P ≤ (P.C.fanin ℓ m + 1) * (P.cD + 1100 * e2_unitA P) :=
      Nat.le_mul_of_pos_left _ hF
    have hsplit : (P.C.fanin ℓ m + 1) * (3 * P.cD + 2100 * e2_unitA P) =
        (P.C.fanin ℓ m + 1) * (2 * P.cD + 1000 * e2_unitA P) +
          (P.C.fanin ℓ m + 1) * (P.cD + 1100 * e2_unitA P) := by ring
    rw [hsplit]
    have h13 : c13 ≤ 1000 * e2_unitA P := by
      refine hc13.trans ?_
      have := Nat.mul_le_mul_left 1000 hA3
      simpa [mul_assoc] using this
    generalize (P.C.fanin ℓ m + 1) * (2 * P.cD + 1000 * e2_unitA P) = X at hc11 ⊢
    generalize (P.C.fanin ℓ m + 1) * (P.cD + 1100 * e2_unitA P) = Y at h5 ⊢
    generalize e2_unitA P = A at *
    generalize opCost P.W P.S = o at *
    omega
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
theorem e2_natCast_mod_modEq (N M : ℕ) : ((N % M : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (M : ℤ)] := by
  rw [Int.ModEq, Int.natCast_mod, Int.emod_emod_of_dvd _ (dvd_refl _)]
theorem e2_item_add_modEq (W a v : ℕ) (pos : Bool) (hv : v ≤ 2 ^ W) :
    ((if pos then (a + v) % 2 ^ W else (a + (2 ^ W - v)) % 2 ^ W : ℕ) : ℤ) ≡
      (a : ℤ) + sg pos * (v : ℤ) [ZMOD ((2 ^ W : ℕ) : ℤ)] := by
  cases pos
  · simp only [Bool.false_eq_true, if_false, sg]
    refine (e2_natCast_mod_modEq _ _).trans ?_
    rw [Int.ModEq]
    push_cast [Nat.cast_sub hv]
    have : (a : ℤ) + (2 ^ W - v) = (a : ℤ) + -1 * v + 2 ^ W := by ring
    rw [this, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · simp only [if_true, sg]
    refine (e2_natCast_mod_modEq _ _).trans ?_
    push_cast; ring_nf; rfl
theorem e2_inNode_run (h : EHyp P) (pos : Bool) (m : ℕ) (hm : m < P.C.size 0) (st : St)
    (e : ECtx P st) (h76 : st.w 76 = m) :
    ∃ st' c, Run P.x P.W P.S (inNode P.ds pos) st st' c ∧
      (∀ s, P.dec st'.dirty (.out 0 m s) ≡ P.dec st.dirty (.out 0 m s) + sg pos *
        (if P.C.Live 0 m s = true then (if P.iv m s then 1 else 0) else 0)
        [ZMOD (modOf P.C P.W P.κ (.out 0 m s) : ℤ)]) ∧
      (∀ n, (∀ s, n ≠ .out 0 m s) → P.dec st'.dirty n = P.dec st.dirty n) ∧
      P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ (∀ i, E2KeepN i → st'.w i = st.w i) ∧
      st'.stk = st.stk ∧ c ≤ 2 * P.cD + 200 * e2_unitA P := by
  have hb := e.bound
  obtain ⟨hA1, hA2, hA3⟩ := e2_opCost_le_unitA P
  obtain ⟨s1, hs1⟩ : ∃ s : St, s = st.set 40 0 := ⟨_, rfl⟩
  have e1 : ECtx P s1 := hs1 ▸ e.e2_setw h 40 (by decide) (by decide) (by decide) 0
    (by positivity)
  obtain ⟨s2, hs2⟩ : ∃ s : St, s = s1.set 41 (s1.w 76) := ⟨_, rfl⟩
  have e2 : ECtx P s2 := hs2 ▸ e1.e2_setw h 41 (by decide) (by decide) (by decide) _ (e1.bound 76)
  have s2_40 : s2.w 40 = 0 := by simp [hs2, hs1, e2_set_w]
  have s2_41 : s2.w 41 = m := by simp [hs2, hs1, e2_set_w, h76]
  obtain ⟨s3, c3, r3, ⟨⟨hvec, -⟩, hk3, -, hd3, hstk3, hb3⟩, hc3⟩ :=
    h.dNode s2 ⟨e2.inv, ⟨by rw [s2_40]; omega, by rw [s2_40, s2_41]; exact hm⟩, e2.bound⟩
  rw [s2_40, s2_41] at hvec
  have e3 : ECtx P s3 := e2.e2_mono h (fun i hi => hk3 i (by omega)) (by rw [hd3]) hb3
  obtain ⟨s4, hs4⟩ : ∃ s : St, s = s3.set 79 (s3.w 43) := ⟨_, rfl⟩
  have e4 : ECtx P s4 := hs4 ▸ e3.e2_setw h 79 (by decide) (by decide) (by decide) _ (e3.bound 43)
  have s4_41 : s4.w 41 = m := by
    rw [hs4, e2_keep_set s3 79 41 _ (by decide), hk3 41 (by decide), s2_41]
  obtain ⟨s5, c5, r5, ⟨hin, hk5, -, hd5, hstk5, hb5⟩, hc5⟩ :=
    h.dIn s4 ⟨e4.inv, show s4.w 41 < P.C.size 0 by rw [s4_41]; exact hm, e4.bound⟩
  rw [s4_41] at hin
  have e5 : ECtx P s5 := e4.e2_mono h (fun i hi => hk5 i (by omega)) (by rw [hd5]) hb5
  obtain ⟨s6, hs6⟩ : ∃ s : St, s = s5.set 99 (s5.w 43) := ⟨_, rfl⟩
  have e6 : ECtx P s6 := hs6 ▸ e5.e2_setw h 99 (by decide) (by decide) (by decide) _ (e5.bound 43)
  have k6 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val ≠ 79 ∧ i.val ≠ 99)) →
      s6.w i = st.w i := by
    intro i hi
    have n79 : i ≠ 79 := by intro he; subst he; simp at hi
    have n99 : i ≠ 99 := by intro he; subst he; simp at hi
    have n40 : i ≠ 40 := by intro he; subst he; simp at hi
    have n41 : i ≠ 41 := by intro he; subst he; simp at hi
    rw [hs6, e2_keep_set _ _ _ _ n99, hk5 i (by omega), hs4, e2_keep_set _ _ _ _ n79,
      hk3 i (by omega), hs2, e2_keep_set _ _ _ _ n41, hs1, e2_keep_set _ _ _ _ n40]
  have s6_40 : s6.w 40 = 0 := by
    rw [hs6, e2_keep_set _ _ _ _ (by decide), hk5 40 (by decide), hs4, e2_keep_set _ _ _ _ (by decide),
      hk3 40 (by decide), s2_40]
  have s6_76 : s6.w 76 = m := (k6 76 (by decide)).trans h76
  have s6_79 : s6.w 79 = (P.C.vec 0 m).toNat := by
    rw [hs6, e2_keep_set _ _ _ _ (by decide), hk5 79 (by decide), hs4, e2_set_w, if_pos rfl, hvec]
  have s6_99 : s6.w 99 = ∑ s ∈ Finset.range (P.C.lanes 0 m), (P.iv m s).toNat * 2 ^ s := by
    rw [hs6, e2_set_w, if_pos rfl, hin]
  have d6 : s6.dirty = st.dirty := by simp [hs6, hd5, hs4, hd3, hs2, hs1]
  have stk6 : s6.stk = st.stk := by simp [hs6, hstk5, hs4, hstk3, hs2, hs1]
  obtain ⟨_, _, _, _, _, _, _, _, _, hLS, hSB, _, _⟩ := lay_bounds P h
  have hblk := blk_lt P h 0 m (Nat.zero_le _) hm
  have hlen := h.len_lt
  have hblkv : s6.w 67 + (s6.w 40 * 2 ^ s6.w 17 + s6.w 76) * 2 ^ s6.w 66 = P.lay.blk 0 m := by
    rw [e6.w67, e6.w17, e6.w66, s6_40, s6_76]; rfl
  obtain ⟨s7, c7, r7, ⟨h78, hk7, hd7, -, hstk7, hb7⟩, hc7⟩ :=
    blkAddr_spec P.x P.W P.S 78 40 76 (by decide) (by decide) (by decide) (by decide) s6
      ⟨e6.bound, by rw [e6.w20, e6.w17, e6.dlen]; exact hLS,
        by rw [e6.w20, e6.w66, e6.dlen]; exact hSB, by rw [e6.dlen]; exact hlen,
        by rw [hblkv]; exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hblk) hlen⟩
  rw [hblkv] at h78
  have k7 : ∀ i : Wd, i ≠ 78 → i.val < 108 → s7.w i = s6.w i := hk7
  have e7 : ECtx P s7 := e6.e2_mono h (fun (i : Wd) (hi : i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨
    i.val = 107) => k7 i (by intro he; subst he; simp at hi) (by omega)) (by rw [hd7]) hb7
  have d7 : s7.dirty = st.dirty := by rw [hd7, d6]
  have s7_79 : s7.w 79 = (P.C.vec 0 m).toNat := by
    rw [k7 79 (by decide) (by decide), s6_79]
  have s7_99 := (k7 99 (by decide) (by decide)).trans s6_99
  have k7' : ∀ i : Wd, E2KeepN i → s7.w i = st.w i := by
    intro i hi
    unfold E2KeepN at hi
    rw [k7 i (by intro he; subst he; simp at hi) (by omega)]
    exact k6 i (by omega)
  have hWl : 1 ≤ P.W := (lay_bounds P h).1
  cases hv : P.C.vec 0 m with
  | true =>
    have hlanes : P.C.lanes 0 m = P.W := by simp [VC.lanes, hv, h.F_eq]
    obtain ⟨s8, hs8⟩ : ∃ s : St, s = s7.set 97 (s7.w 99) := ⟨_, rfl⟩
    have e8 : ECtx P s8 := hs8 ▸ e7.e2_setw h 97 (by decide) (by decide) (by decide) _
      (e7.bound 99)
    have s8_78 : s8.w 78 = P.lay.blk 0 m := by rw [hs8, e2_keep_set _ _ _ _ (by decide), h78]
    have s8_97 : s8.w 97 = ∑ s ∈ Finset.range P.W, (P.iv m s).toNat * 2 ^ s := by
      rw [hs8, e2_set_w, if_pos rfl, s7_99, hlanes]
    obtain ⟨s9, c9, r9, ⟨hout, hoth, hfr, e9, hk9', hstk9⟩, hc9⟩ :=
      incOut_spec P h pos m hm hv s8 ⟨e8, s8_78⟩
    have hk9 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 93) ∨ i.val = 94 ∨ i.val = 96 ∨
        i.val = 99 ∨ (102 ≤ i.val ∧ i.val < 108)) → s9.w i = s8.w i := hk9'
    have d8 : s8.dirty = st.dirty := by rw [hs8]; simp [d7]
    refine ⟨s9, opCost P.W P.S + (opCost P.W P.S + (c3 + (opCost P.W P.S + (c5 +
      (opCost P.W P.S + (c7 + ((opCost P.W P.S + c9) + ctlCost))))))), ?_, ?_, ?_, ?_, e9,
      ?_, ?_, ?_⟩
    · have q1 : Run P.x P.W P.S (.op (.zero 40)) st s1 (opCost P.W P.S) := by
        rw [hs1]; exact e2_run_op _ st trivial
      have q2 : Run P.x P.W P.S (.op (.copy 41 76)) s1 s2 (opCost P.W P.S) := by
        rw [hs2]; exact e2_run_op _ s1 trivial
      have q4 : Run P.x P.W P.S (.op (.copy 79 43)) s3 s4 (opCost P.W P.S) := by
        rw [hs4]; exact e2_run_op _ s3 trivial
      have q6 : Run P.x P.W P.S (.op (.copy 99 43)) s5 s6 (opCost P.W P.S) := by
        rw [hs6]; exact e2_run_op _ s5 trivial
      have q8 : Run P.x P.W P.S (.op (.copy 97 99)) s7 s8 (opCost P.W P.S) := by
        rw [hs8]; exact e2_run_op _ s7 trivial
      simp only [inNode, seqs]
      refine Run.seq q1 (Run.seq q2 (Run.seq r3 (Run.seq q4 (Run.seq r5 (Run.seq q6
        (Run.seq r7 (Run.iteT (by rw [s7_79, hv]; rfl) (Run.seq q8 r9))))))))
    · intro s
      rw [← d8]
      simp only [modOf, hv, if_true]
      by_cases hs : s < P.W
      · refine (hout s hs).trans ?_
        have hl : P.C.Live 0 m s = true := by
          simp [VC.Live, hm, hlanes, hs]
        rw [hl, if_pos rfl, s8_97, e2_testBit_packed]
        simp only [hs, decide_true, Bool.true_and]
        cases P.iv m s <;> simp
      · have hl : P.C.Live 0 m s = false := by
          simp [VC.Live, hlanes, hs]
        rw [hl, hoth _ (fun s' hs' he => by cases he; exact hs hs')]
        simp
    · intro n hn
      rw [← d8]; exact hoth n (fun s _ => hn s)
    · rw [← d8]; exact hfr
    · intro i hi
      unfold E2KeepN at hi
      rw [hk9 i (by omega), hs8, e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi)]
      exact k7' i hi
    · rw [hstk9, hs8]; simp [hstk7, stk6]
    · simp only at hc3 hc5 hc7 hc9
      have h9 : c9 ≤ 100 * e2_unitA P := by
        refine hc9.trans ?_
        unfold e2_unitA
        have h1 : 0 < (Nat.log 2 P.W + 2) ^ 2 := by positivity
        have : (P.κ + 1) * P.stepC ≤ (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1)
        calc 100 * (P.κ + 1) * P.stepC = 100 * ((P.κ + 1) * P.stepC) := by ring
          _ ≤ 100 * ((P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC) :=
            Nat.mul_le_mul_left _ this
      generalize e2_unitA P = A at *
      generalize opCost P.W P.S = o at *
      omega
  | false =>
    have hlanes : P.C.lanes 0 m = 1 := by simp [VC.lanes, hv]
    obtain ⟨s8, hs8⟩ : ∃ s : St, s = { s7 with da := s7.w 78 } := ⟨_, rfl⟩
    obtain ⟨s9, hs9⟩ : ∃ s : St, s = s8.set 100 (rdBits s8.dirty s8.da P.W) := ⟨_, rfl⟩
    obtain ⟨s10, hs10⟩ : ∃ s : St, s = s9.set 100 (if pos then (s9.w 100 + s9.w 99) % 2 ^ P.W
        else (s9.w 100 + (2 ^ P.W - s9.w 99)) % 2 ^ P.W) := ⟨_, rfl⟩
    obtain ⟨s11, hs11⟩ : ∃ s : St,
        s = { s10 with dirty := (wrBits s10.dirty s10.da P.W (s10.w 100)) } := ⟨_, rfl⟩
    have hslot : P.lay.slot 0 m 0 = P.lay.blk 0 m := by simp [Lay.slot]
    have hSl : Slot P.C P.lay 0 m 0 := by simp [Slot, hv]
    have d10 : s10.dirty = st.dirty := by simp [hs10, hs9, hs8, d7]
    have da10 : s10.da = P.lay.blk 0 m := by simp [hs10, hs9, hs8, h78]
    have old : (s9.w 100 : ℤ) = P.dec st.dirty (.out 0 m 0) := by
      rw [hs9, e2_set_w, if_pos rfl, hs8]
      simp only []
      rw [d7, h78, ← hslot, item_read P h 0 m 0 (Nat.zero_le _) hm hv hSl _ e.dlen]
      simp [itemName]
    have v99 : s9.w 99 = (P.iv m 0).toNat := by
      rw [hs9, e2_keep_set _ _ _ _ (by decide), hs8]
      simp only []
      rw [s7_99, hlanes]; simp
    have hu : (s10.w 100 : ℤ) ≡ P.dec st.dirty (.out 0 m 0) + sg pos *
        ((P.iv m 0).toNat : ℤ) [ZMOD ((2 ^ P.W : ℕ) : ℤ)] := by
      have hle : s9.w 99 ≤ 2 ^ P.W := by
        rw [v99]
        have h2 : 1 ≤ 2 ^ P.W := Nat.one_le_two_pow
        have h3 : (P.iv m 0).toNat ≤ 1 := Bool.toNat_le _
        omega
      rw [hs10, e2_set_w, if_pos rfl, ← old, ← v99]
      exact e2_item_add_modEq P.W _ _ pos hle
    obtain ⟨hwd, hwf⟩ := item_write P h 0 m 0 (Nat.zero_le _) hm hv hSl s10.dirty
      (by rw [d10]; exact e.dlen) (s10.w 100)
    have d11 : s11.dirty = wrBits st.dirty (P.lay.slot 0 m 0) P.W (s10.w 100) := by
      rw [hs11]; simp only []; rw [d10, da10, hslot]
    have hu100 : s10.w 100 < 2 ^ P.W := by
      rw [hs10, e2_set_w, if_pos rfl]; cases pos <;> exact Nat.mod_lt _ (by positivity)
    have dec11 : P.dec s11.dirty = Function.update (P.dec st.dirty) (.out 0 m 0)
        ((s10.w 100 : ℕ) : ℤ) := by
      rw [d11, ← d10, hwd, Nat.mod_eq_of_lt hu100]; simp [itemName]
    have e10 : ECtx P s10 := by
      have e8 : ECtx P s8 := e7.e2_mono h (fun i _ => by rw [hs8]) (by rw [hs8]) (by
        rw [hs8]; exact e7.bound)
      have e9 : ECtx P s9 := hs9 ▸ e8.e2_setw h 100 (by decide) (by decide) (by decide) _ (by
        exact e2_rdBits_lt _ _ _)
      exact hs10 ▸ e9.e2_setw h 100 (by decide) (by decide) (by decide) _ (by
        cases pos <;> exact Nat.mod_lt _ (by positivity))
    have e11 : ECtx P s11 := e10.e2_mono h (fun i _ => by rw [hs11]) (by
      rw [hs11]; simp [wrBits]) (by rw [hs11]; exact e10.bound)
    refine ⟨s11, opCost P.W P.S + (opCost P.W P.S + (c3 + (opCost P.W P.S + (c5 +
      (opCost P.W P.S + (c7 + ((opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S +
        opCost P.W P.S))) + ctlCost))))))), ?_, ?_, ?_, ?_, e11, ?_, ?_, ?_⟩
    · have q1 : Run P.x P.W P.S (.op (.zero 40)) st s1 (opCost P.W P.S) := by
        rw [hs1]; exact e2_run_op _ st trivial
      have q2 : Run P.x P.W P.S (.op (.copy 41 76)) s1 s2 (opCost P.W P.S) := by
        rw [hs2]; exact e2_run_op _ s1 trivial
      have q4 : Run P.x P.W P.S (.op (.copy 79 43)) s3 s4 (opCost P.W P.S) := by
        rw [hs4]; exact e2_run_op _ s3 trivial
      have q6 : Run P.x P.W P.S (.op (.copy 99 43)) s5 s6 (opCost P.W P.S) := by
        rw [hs6]; exact e2_run_op _ s5 trivial
      have q8 : Run P.x P.W P.S (.op (.setDA 78)) s7 s8 (opCost P.W P.S) := by
        rw [hs8]; exact e2_run_op _ s7 trivial
      have q9 : Run P.x P.W P.S (.op (.loadD 100)) s8 s9 (opCost P.W P.S) := by
        rw [hs9]; exact e2_run_op _ s8 trivial
      have q10 : Run P.x P.W P.S (.op (if pos then .add 100 100 99 else .sub 100 100 99))
          s9 s10 (opCost P.W P.S) := by
        rw [hs10]; cases pos <;> exact e2_run_op _ s9 trivial
      have q11 : Run P.x P.W P.S (.op (.storeD 100)) s10 s11 (opCost P.W P.S) := by
        rw [hs11]; exact e2_run_op _ s10 trivial
      simp only [inNode, seqs]
      refine Run.seq q1 (Run.seq q2 (Run.seq r3 (Run.seq q4 (Run.seq r5 (Run.seq q6
        (Run.seq r7 (Run.iteF (by rw [s7_79, hv]; rfl) (Run.seq q8 (Run.seq q9 (Run.seq q10 q11))))))))))
    · intro s
      rw [dec11]
      simp only [modOf, hv, Bool.false_eq_true, if_false]
      by_cases hs : s = 0
      · subst hs
        rw [Function.update_self]
        have hl : P.C.Live 0 m 0 = true := by simp [VC.Live, hm, hlanes]
        rw [hl, if_pos rfl]
        refine hu.trans ?_
        push_cast
        cases P.iv m 0 <;> simp
      · rw [Function.update_of_ne (by intro he; cases he; exact hs rfl)]
        have hl : P.C.Live 0 m s = false := by simp [VC.Live, hlanes]; omega
        rw [hl]; simp
    · intro n hn
      rw [dec11, Function.update_of_ne (hn 0)]
    · rw [d11, ← d10]; exact hwf
    · intro i hi
      unfold E2KeepN at hi
      have : s11.w i = s7.w i := by
        rw [hs11]; simp only []
        rw [hs10, e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hs9,
          e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hs8]
      rw [this]; exact k7' i (by unfold E2KeepN; exact hi)
    · rw [hs11]; simp only []; rw [hs10]; simp [hs9, hs8, hstk7, stk6]
    · simp only at hc3 hc5 hc7
      generalize e2_unitA P = A at *
      generalize opCost P.W P.S = o at *
      have : ctlCost = 100 := rfl
      omega
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
theorem e2_sum_fanin_le (h : EHyp P) (ℓ : ℕ) (hℓ : ℓ ≤ P.C.depth) :
    ∑ i ∈ Finset.range (P.C.size ℓ), (P.C.fanin ℓ i + 1) ≤ P.E := by
  refine le_trans ?_ (h.work ℓ hℓ)
  unfold levelWork
  apply Finset.sum_le_sum
  intro i _
  omega
theorem e2_size_le_E (h : EHyp P) (ℓ : ℕ) (hℓ : ℓ ≤ P.C.depth) : P.C.size ℓ ≤ P.E := by
  refine le_trans ?_ (e2_sum_fanin_le P h ℓ hℓ)
  calc P.C.size ℓ = ∑ i ∈ Finset.range (P.C.size ℓ), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by omega)
theorem e2_dvdOK (h : EHyp P) : DvdOK P.C P.W P.κ :=
  ⟨h.κ_le.2, h.md_dvdW, h.md_dvdV⟩
theorem e2_succ_lt_pow (h : EHyp P) (ℓ m : ℕ) (hℓ : ℓ ≤ P.C.depth) (hm : m < P.C.size ℓ) :
    m + 1 < 2 ^ P.W := by
  have h1 := h.size_le ℓ hℓ
  have h2 := (lay_bounds P h).2.2.2.2.2.2.1
  have : 2 ^ P.LS < 2 ^ P.W := Nat.pow_lt_pow_right (by norm_num) h2
  omega
theorem stepProg_spec (h : EHyp P) : HStepE P := by
  intro k pos st ⟨e, h1, hℓ, h71⟩
  obtain ⟨hA1, hA2, hA3⟩ := e2_opCost_le_unitA P
  generalize hℓdef : st.w 70 = ℓ at h1 hℓ h71
  have h71' : st.w 71 = ℓ - 1 := by omega
  set μ0 := P.dec st.dirty with hμ0
  obtain ⟨s1, hs1⟩ : ∃ s : St, s = st.set 40 (st.w 70) := ⟨_, rfl⟩
  have e1 : ECtx P s1 := hs1 ▸ e.e2_setw h 40 (by decide) (by decide) (by decide) _ (e.bound 70)
  have s1_40 : s1.w 40 = ℓ := by rw [hs1, e2_set_w, if_pos rfl, hℓdef]
  obtain ⟨s2, c2, r2, ⟨hsz, hk2, -, hd2, hstk2, hb2⟩, hc2⟩ :=
    h.dSize s1 ⟨e1.inv, show s1.w 40 ≤ P.C.depth by rw [s1_40]; exact hℓ, e1.bound⟩
  rw [s1_40] at hsz
  have e2 : ECtx P s2 := e1.e2_mono h (fun i hi => hk2 i (by omega)) (by rw [hd2]) hb2
  obtain ⟨s3, hs3⟩ : ∃ s : St, s = s2.set 77 (s2.w 43) := ⟨_, rfl⟩
  have e3 : ECtx P s3 := hs3 ▸ e2.e2_setw h 77 (by decide) (by decide) (by decide) _ (e2.bound 43)
  obtain ⟨s4, hs4⟩ : ∃ s : St, s = s3.set 76 0 := ⟨_, rfl⟩
  have e4 : ECtx P s4 := hs4 ▸ e3.e2_setw h 76 (by decide) (by decide) (by decide) 0 (by positivity)
  obtain ⟨s5, hs5⟩ : ∃ s : St, s = s4.set 92 (if s4.w 76 < s4.w 77 then 1 else 0) := ⟨_, rfl⟩
  have e5 : ECtx P s5 := hs5 ▸ e4.e2_setw h 92 (by decide) (by decide) (by decide) _ (by
    have := Nat.one_lt_two_pow_iff.mpr (show P.W ≠ 0 by have := (lay_bounds P h).1; omega)
    split_ifs <;> omega)
  have k5 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) →
      s5.w i = st.w i := by
    intro i hi
    rw [hs5, e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hs4,
      e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hs3,
      e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hk2 i (by omega), hs1,
      e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi)]
  have s5_76 : s5.w 76 = 0 := by simp [hs5, hs4, e2_set_w]
  have s5_77 : s5.w 77 = P.C.size ℓ := by simp [hs5, hs4, hs3, e2_set_w, hsz]
  have s5_92 : s5.w 92 = if s5.w 76 < s5.w 77 then 1 else 0 := by
    simp [hs5, hs4, hs3, e2_set_w]
  have d5 : s5.dirty = st.dirty := by simp [hs5, hs4, hs3, hd2, hs1]
  have stk5 : s5.stk = st.stk := by simp [hs5, hs4, hs3, hstk2, hs1]
  let U := 3 * P.cD + 2200 * e2_unitA P + ctlCost
  let Φ : St → St → ℕ := fun _ s =>
    ∑ i ∈ Finset.Ico (s.w 76) (P.C.size ℓ), (P.C.fanin ℓ i + 1) * U
  let Inv : St → St → Prop := fun _ s =>
    ECtx P s ∧ s.w 77 = P.C.size ℓ ∧ s.w 76 ≤ P.C.size ℓ ∧
      s.w 92 = (if s.w 76 < s.w 77 then 1 else 0) ∧
      P.cong (P.dec s.dirty) (updTo P.C k pos ℓ (s.w 76) μ0) ∧ P.frame st.dirty s.dirty ∧
      KeepStep st s ∧ s.stk = st.stk
  have hloop := e2_loopPot (x := P.x) (W := P.W) (S := P.S) (k := 92)
    (P := seqs [processNode P.ds k pos, .op (.inc 76), .op (.lt 92 76 77)])
    (pre := fun s => s = s5) (Inv := Inv) Φ
    (by
      intro st0 hst0
      rw [hst0]
      refine ⟨e5, s5_77, by rw [s5_76]; omega, s5_92, ?_, ?_, k5, stk5⟩
      · rw [s5_76, updTo_zero, d5]; exact mcong_refl _ _ _ _
      · rw [d5]; exact frame_refl P _)
    (by
      intro st0 _ s ⟨es, s77, s76, s92, scg, sfr, skp, sstk⟩ hodd
      have hlt : s.w 76 < P.C.size ℓ := by
        by_contra hc
        rw [s92, if_neg (by rw [s77]; exact hc)] at hodd
        simp at hodd
      generalize hm : s.w 76 = m at hlt s76 scg
      have s70 : s.w 70 = ℓ := (skp 70 (by decide)).trans hℓdef
      have s71 : s.w 71 = ℓ - 1 := (skp 71 (by decide)).trans h71'
      obtain ⟨t1, c1, rt1, tcg, tfr, et1, tk1, tstk1, tc1⟩ :=
        e2_processNode_run P h k pos ℓ m h1 hℓ hlt s es s70 s71 hm
      obtain ⟨t2, ht2⟩ : ∃ t : St, t = t1.set 76 ((t1.w 76 + 1) % 2 ^ P.W) := ⟨_, rfl⟩
      have t1_76 : t1.w 76 = m := (tk1 76 (by unfold E2KeepN; decide)).trans hm
      have t2_76 : t2.w 76 = m + 1 := by
        rw [ht2, e2_set_w, if_pos rfl, t1_76, Nat.mod_eq_of_lt (e2_succ_lt_pow P h ℓ m hℓ hlt)]
      have et2 : ECtx P t2 := ht2 ▸ et1.e2_setw h 76 (by decide) (by decide) (by decide) _
        (Nat.mod_lt _ (by positivity))
      obtain ⟨t3, ht3⟩ : ∃ t : St, t = t2.set 92 (if t2.w 76 < t2.w 77 then 1 else 0) :=
        ⟨_, rfl⟩
      have et3 : ECtx P t3 := ht3 ▸ et2.e2_setw h 92 (by decide) (by decide) (by decide) _ (by
        have := Nat.one_lt_two_pow_iff.mpr (show P.W ≠ 0 by have := (lay_bounds P h).1; omega)
        split_ifs <;> omega)
      have t3_76 : t3.w 76 = m + 1 := by rw [ht3, e2_keep_set _ _ _ _ (by decide), t2_76]
      have t3_77 : t3.w 77 = P.C.size ℓ := by
        rw [ht3, e2_keep_set _ _ _ _ (by decide), ht2, e2_keep_set _ _ _ _ (by decide),
          tk1 77 (by unfold E2KeepN; decide), s77]
      refine ⟨t3, c1 + (opCost P.W P.S + opCost P.W P.S), ?_, ⟨et3, t3_77, by omega, ?_, ?_, ?_,
        ?_, ?_⟩, ?_⟩
      · have q2 : Run P.x P.W P.S (.op (.inc 76)) t1 t2 (opCost P.W P.S) := by
          rw [ht2]; exact e2_run_op _ t1 trivial
        have q3 : Run P.x P.W P.S (.op (.lt 92 76 77)) t2 t3 (opCost P.W P.S) := by
          rw [ht3]; exact e2_run_op _ t2 trivial
        simp only [seqs]
        exact Run.seq rt1 (Run.seq q2 q3)
      · rw [ht3, e2_set_w, if_pos rfl, e2_keep_set _ _ _ _ (by decide),
          e2_keep_set _ _ _ _ (by decide)]
      · have dt3 : t3.dirty = t1.dirty := by rw [ht3, ht2]; rfl
        rw [dt3, t3_76]
        exact mcong_trans _ _ _ tcg (updTo_succ P.C P.W P.κ (e2_dvdOK P h) k pos ℓ m h1 hℓ μ0 _ scg)
      · have dt3 : t3.dirty = t1.dirty := by rw [ht3, ht2]; rfl
        rw [dt3]; exact frame_trans P sfr tfr
      · intro i hi
        rw [ht3, e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), ht2,
          e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi),
          tk1 i (by unfold E2KeepN; omega), skp i hi]
      · rw [ht3, ht2]; simp [tstk1, sstk]
      · 
        have hsplit : Φ st0 s = (P.C.fanin ℓ m + 1) * U + Φ st0 t3 := by
          simp only [Φ]
          rw [hm, t3_76, Finset.sum_eq_sum_Ico_succ_bot hlt]
        rw [hsplit]
        have hF : 1 ≤ P.C.fanin ℓ m + 1 := by omega
        have hU : (P.C.fanin ℓ m + 1) * U = (P.C.fanin ℓ m + 1) * (3 * P.cD + 2100 * e2_unitA P) +
            (P.C.fanin ℓ m + 1) * (100 * e2_unitA P + ctlCost) := by simp only [U]; ring
        have h5 : 100 * e2_unitA P + ctlCost ≤ (P.C.fanin ℓ m + 1) * (100 * e2_unitA P + ctlCost) :=
          Nat.le_mul_of_pos_left _ hF
        rw [hU]
        generalize (P.C.fanin ℓ m + 1) * (3 * P.cD + 2100 * e2_unitA P) = X at tc1 ⊢
        generalize (P.C.fanin ℓ m + 1) * (100 * e2_unitA P + ctlCost) = Y at h5 ⊢
        generalize e2_unitA P = A at *
        generalize opCost P.W P.S = o at *
        omega)
  obtain ⟨s6, c6, r6, ⟨⟨e6, s77, s76, s92, scg, sfr, skp, sstk⟩, heven⟩, hc6⟩ := hloop s5 rfl
  have hfull : P.C.size ℓ ≤ s6.w 76 := by
    by_contra hc
    rw [s92, if_pos (by rw [s77]; omega)] at heven
    simp at heven
  refine ⟨s6, opCost P.W P.S + (c2 + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + c6)))),
    ?_, ?_, ?_⟩
  · have q1 : Run P.x P.W P.S (.op (.copy 40 70)) st s1 (opCost P.W P.S) := by
      rw [hs1]; exact e2_run_op _ st trivial
    have q3 : Run P.x P.W P.S (.op (.copy 77 43)) s2 s3 (opCost P.W P.S) := by
      rw [hs3]; exact e2_run_op _ s2 trivial
    have q4 : Run P.x P.W P.S (.op (.zero 76)) s3 s4 (opCost P.W P.S) := by
      rw [hs4]; exact e2_run_op _ s3 trivial
    have q5 : Run P.x P.W P.S (.op (.lt 92 76 77)) s4 s5 (opCost P.W P.S) := by
      rw [hs5]; exact e2_run_op _ s4 trivial
    simp only [stepProg, seqs]
    exact Run.seq q1 (Run.seq r2 (Run.seq q3 (Run.seq q4 (Run.seq q5 r6))))
  · refine ⟨?_, sfr, e6, skp, sstk⟩
    rw [hℓdef, ← updTo_full P.C k pos ℓ _ hfull μ0]
    exact scg
  · 
    have hc2' : c2 ≤ P.cD := hc2
    have hc6' : c6 ≤ Φ s5 s5 + ctlCost := hc6
    clear hc2 hc6
    have hΦ : Φ s5 s5 ≤ P.E * U := by
      simp only [Φ]
      rw [s5_76, ← Finset.range_eq_Ico, ← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (e2_sum_fanin_le P h ℓ hℓ)
    unfold EP.stepBound
    have hAeq : (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC = e2_unitA P := rfl
    rw [hAeq]
    have hEU : P.E * U ≤ P.E * (3 * P.cD + 2300 * e2_unitA P) := by
      apply Nat.mul_le_mul_left; simp only [U]; omega
    have : 10 ^ 4 * (P.E + 1) * (P.cD + e2_unitA P) =
        10 ^ 4 * (P.E * (P.cD + e2_unitA P)) + 10 ^ 4 * (P.cD + e2_unitA P) := by ring
    rw [this]
    have h2 : P.E * (3 * P.cD + 2300 * e2_unitA P) ≤ 2300 * (P.E * (P.cD + e2_unitA P)) := by
      nlinarith
    generalize P.E * (P.cD + e2_unitA P) = Z at h2 ⊢
    generalize P.E * (3 * P.cD + 2300 * e2_unitA P) = Y at hEU h2
    generalize P.E * U = X at hΦ hEU
    generalize e2_unitA P = A at *
    generalize opCost P.W P.S = o at *
    have : ctlCost = 100 := rfl
    beta_reduce
    omega
theorem stepInProg_spec (h : EHyp P) : HInE P := by
  intro pos st e
  obtain ⟨hA1, hA2, hA3⟩ := e2_opCost_le_unitA P
  set μ0 := P.dec st.dirty with hμ0
  obtain ⟨s1, hs1⟩ : ∃ s : St, s = st.set 40 0 := ⟨_, rfl⟩
  have e1 : ECtx P s1 := hs1 ▸ e.e2_setw h 40 (by decide) (by decide) (by decide) 0 (by positivity)
  have s1_40 : s1.w 40 = 0 := by rw [hs1, e2_set_w, if_pos rfl]
  obtain ⟨s2, c2, r2, ⟨hsz, hk2, -, hd2, hstk2, hb2⟩, hc2⟩ :=
    h.dSize s1 ⟨e1.inv, show s1.w 40 ≤ P.C.depth by rw [s1_40]; omega, e1.bound⟩
  rw [s1_40] at hsz
  have e2 : ECtx P s2 := e1.e2_mono h (fun i hi => hk2 i (by omega)) (by rw [hd2]) hb2
  obtain ⟨s3, hs3⟩ : ∃ s : St, s = s2.set 77 (s2.w 43) := ⟨_, rfl⟩
  have e3 : ECtx P s3 := hs3 ▸ e2.e2_setw h 77 (by decide) (by decide) (by decide) _ (e2.bound 43)
  obtain ⟨s4, hs4⟩ : ∃ s : St, s = s3.set 76 0 := ⟨_, rfl⟩
  have e4 : ECtx P s4 := hs4 ▸ e3.e2_setw h 76 (by decide) (by decide) (by decide) 0 (by positivity)
  obtain ⟨s5, hs5⟩ : ∃ s : St, s = s4.set 92 (if s4.w 76 < s4.w 77 then 1 else 0) := ⟨_, rfl⟩
  have e5 : ECtx P s5 := hs5 ▸ e4.e2_setw h 92 (by decide) (by decide) (by decide) _ (by
    have := Nat.one_lt_two_pow_iff.mpr (show P.W ≠ 0 by have := (lay_bounds P h).1; omega)
    split_ifs <;> omega)
  have k5 : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) →
      s5.w i = st.w i := by
    intro i hi
    rw [hs5, e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hs4,
      e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hs3,
      e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), hk2 i (by omega), hs1,
      e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi)]
  have s5_76 : s5.w 76 = 0 := by simp [hs5, hs4, e2_set_w]
  have s5_77 : s5.w 77 = P.C.size 0 := by simp [hs5, hs4, hs3, e2_set_w, hsz]
  have s5_92 : s5.w 92 = if s5.w 76 < s5.w 77 then 1 else 0 := by
    simp [hs5, hs4, hs3, e2_set_w]
  have d5 : s5.dirty = st.dirty := by simp [hs5, hs4, hs3, hd2, hs1]
  have stk5 : s5.stk = st.stk := by simp [hs5, hs4, hs3, hstk2, hs1]
  let U := 2 * P.cD + 300 * e2_unitA P + ctlCost
  let Φ : St → St → ℕ := fun _ s => (P.C.size 0 - s.w 76) * U
  let Inv : St → St → Prop := fun _ s =>
    ECtx P s ∧ s.w 77 = P.C.size 0 ∧ s.w 76 ≤ P.C.size 0 ∧
      s.w 92 = (if s.w 76 < s.w 77 then 1 else 0) ∧
      P.cong (P.dec s.dirty) (inTo P.C P.iv (sg pos) (s.w 76) μ0) ∧
      P.frame st.dirty s.dirty ∧ KeepStep st s ∧ s.stk = st.stk
  have hloop := e2_loopPot (x := P.x) (W := P.W) (S := P.S) (k := 92)
    (P := seqs [inNode P.ds pos, .op (.inc 76), .op (.lt 92 76 77)])
    (pre := fun s => s = s5) (Inv := Inv) Φ
    (by
      intro st0 hst0
      rw [hst0]
      refine ⟨e5, s5_77, by rw [s5_76]; omega, s5_92, ?_, ?_, k5, stk5⟩
      · rw [s5_76, inTo_zero, d5]; exact mcong_refl _ _ _ _
      · rw [d5]; exact frame_refl P _)
    (by
      intro st0 _ s ⟨es, s77, s76, s92, scg, sfr, skp, sstk⟩ hodd
      have hlt : s.w 76 < P.C.size 0 := by
        by_contra hc
        rw [s92, if_neg (by rw [s77]; exact hc)] at hodd
        simp at hodd
      generalize hm : s.w 76 = m at hlt s76 scg
      obtain ⟨t1, c1, rt1, tout, toth, tfr, et1, tk1, tstk1, tc1⟩ :=
        e2_inNode_run P h pos m hlt s es hm
      obtain ⟨t2, ht2⟩ : ∃ t : St, t = t1.set 76 ((t1.w 76 + 1) % 2 ^ P.W) := ⟨_, rfl⟩
      have t1_76 : t1.w 76 = m := (tk1 76 (by unfold E2KeepN; decide)).trans hm
      have t2_76 : t2.w 76 = m + 1 := by
        rw [ht2, e2_set_w, if_pos rfl, t1_76,
          Nat.mod_eq_of_lt (e2_succ_lt_pow P h 0 m (Nat.zero_le _) hlt)]
      have et2 : ECtx P t2 := ht2 ▸ et1.e2_setw h 76 (by decide) (by decide) (by decide) _
        (Nat.mod_lt _ (by positivity))
      obtain ⟨t3, ht3⟩ : ∃ t : St, t = t2.set 92 (if t2.w 76 < t2.w 77 then 1 else 0) :=
        ⟨_, rfl⟩
      have et3 : ECtx P t3 := ht3 ▸ et2.e2_setw h 92 (by decide) (by decide) (by decide) _ (by
        have := Nat.one_lt_two_pow_iff.mpr (show P.W ≠ 0 by have := (lay_bounds P h).1; omega)
        split_ifs <;> omega)
      have t3_76 : t3.w 76 = m + 1 := by rw [ht3, e2_keep_set _ _ _ _ (by decide), t2_76]
      have t3_77 : t3.w 77 = P.C.size 0 := by
        rw [ht3, e2_keep_set _ _ _ _ (by decide), ht2, e2_keep_set _ _ _ _ (by decide),
          tk1 77 (by unfold E2KeepN; decide), s77]
      refine ⟨t3, c1 + (opCost P.W P.S + opCost P.W P.S), ?_, ⟨et3, t3_77, by omega, ?_, ?_, ?_,
        ?_, ?_⟩, ?_⟩
      · have q2 : Run P.x P.W P.S (.op (.inc 76)) t1 t2 (opCost P.W P.S) := by
          rw [ht2]; exact e2_run_op _ t1 trivial
        have q3 : Run P.x P.W P.S (.op (.lt 92 76 77)) t2 t3 (opCost P.W P.S) := by
          rw [ht3]; exact e2_run_op _ t2 trivial
        simp only [seqs]
        exact Run.seq rt1 (Run.seq q2 q3)
      · rw [ht3, e2_set_w, if_pos rfl, e2_keep_set _ _ _ _ (by decide),
          e2_keep_set _ _ _ _ (by decide)]
      · have dt3 : t3.dirty = t1.dirty := by rw [ht3, ht2]; rfl
        rw [dt3, t3_76]
        exact e2_inTo_succ P.C P.iv P.W P.κ (sg pos) m μ0 _ _ scg tout toth
      · have dt3 : t3.dirty = t1.dirty := by rw [ht3, ht2]; rfl
        rw [dt3]; exact frame_trans P sfr tfr
      · intro i hi
        rw [ht3, e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi), ht2,
          e2_keep_set _ _ _ _ (by intro he; subst he; simp at hi),
          tk1 i (by unfold E2KeepN; omega), skp i hi]
      · rw [ht3, ht2]; simp [tstk1, sstk]
      · 
        have hsplit : Φ st0 s = U + Φ st0 t3 := by
          simp only [Φ]
          rw [hm, t3_76]
          have : P.C.size 0 - m = (P.C.size 0 - (m + 1)) + 1 := by omega
          rw [this, add_mul, one_mul, add_comm]
        rw [hsplit]
        simp only [U]
        generalize e2_unitA P = A at *
        generalize opCost P.W P.S = o at *
        omega)
  obtain ⟨s6, c6, r6, ⟨⟨e6, s77, s76, s92, scg, sfr, skp, sstk⟩, heven⟩, hc6⟩ := hloop s5 rfl
  have hfull : P.C.size 0 ≤ s6.w 76 := by
    by_contra hc
    rw [s92, if_pos (by rw [s77]; omega)] at heven
    simp at heven
  refine ⟨s6, opCost P.W P.S + (c2 + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + c6)))),
    ?_, ?_, ?_⟩
  · have q1 : Run P.x P.W P.S (.op (.zero 40)) st s1 (opCost P.W P.S) := by
      rw [hs1]; exact e2_run_op _ st trivial
    have q3 : Run P.x P.W P.S (.op (.copy 77 43)) s2 s3 (opCost P.W P.S) := by
      rw [hs3]; exact e2_run_op _ s2 trivial
    have q4 : Run P.x P.W P.S (.op (.zero 76)) s3 s4 (opCost P.W P.S) := by
      rw [hs4]; exact e2_run_op _ s3 trivial
    have q5 : Run P.x P.W P.S (.op (.lt 92 76 77)) s4 s5 (opCost P.W P.S) := by
      rw [hs5]; exact e2_run_op _ s4 trivial
    simp only [stepInProg, seqs]
    exact Run.seq q1 (Run.seq r2 (Run.seq q3 (Run.seq q4 (Run.seq q5 r6))))
  · refine ⟨?_, sfr, e6, skp, sstk⟩
    rw [← inTo_full P.C P.iv (sg pos) _ hfull μ0]
    exact scg
  · 
    have hc2' : c2 ≤ P.cD := hc2
    have hc6' : c6 ≤ Φ s5 s5 + ctlCost := hc6
    clear hc2 hc6
    have hΦ : Φ s5 s5 ≤ P.E * U := by
      simp only [Φ]
      rw [s5_76, Nat.sub_zero]
      exact Nat.mul_le_mul_right _ (e2_size_le_E P h 0 (Nat.zero_le _))
    unfold EP.stepBound
    have hAeq : (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC = e2_unitA P := rfl
    rw [hAeq]
    have hEU : P.E * U ≤ P.E * (3 * P.cD + 2300 * e2_unitA P) := by
      apply Nat.mul_le_mul_left; simp only [U]; omega
    have : 10 ^ 4 * (P.E + 1) * (P.cD + e2_unitA P) =
        10 ^ 4 * (P.E * (P.cD + e2_unitA P)) + 10 ^ 4 * (P.cD + e2_unitA P) := by ring
    rw [this]
    have h2 : P.E * (3 * P.cD + 2300 * e2_unitA P) ≤ 2300 * (P.E * (P.cD + e2_unitA P)) := by
      nlinarith
    generalize P.E * (P.cD + e2_unitA P) = Z at h2 ⊢
    generalize P.E * (3 * P.cD + 2300 * e2_unitA P) = Y at hEU h2
    generalize P.E * U = X at hΦ hEU
    generalize e2_unitA P = A at *
    generalize opCost P.W P.S = o at *
    have : ctlCost = 100 := rfl
    beta_reduce
    omega
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
open CatalyticSorting494.Sorting
theorem xorPrefix_getD (y z : List Bool) (hyz : y.length ≤ z.length) (p : ℕ) :
    (xorPrefix y z).getD p false = xor (z.getD p false) (y.getD p false) := by
  induction y generalizing z p with
  | nil => simp [xorPrefix]
  | cons o os ih =>
    cases z with
    | nil => simp at hyz
    | cons t z =>
      cases p with
      | zero => simp [xorPrefix]
      | succ p =>
        simp only [xorPrefix, List.getD_cons_succ]
        exact ih z (by simpa using hyz) p
theorem xorPrefix_length (y z : List Bool) (hyz : y.length ≤ z.length) :
    (xorPrefix y z).length = z.length := by
  induction y generalizing z with
  | nil => simp [xorPrefix]
  | cons o os ih =>
    cases z with
    | nil => simp at hyz
    | cons t z => simp [xorPrefix, ih z (by simpa using hyz)]
theorem ECtx.set' {P : EP} (h : EHyp P) {st : St} (e : ECtx P st) (d : Wd) (hd : 40 ≤ d.val)
    (hd2 : ¬ (64 ≤ d.val ∧ d.val < 70)) (hd3 : d.val ≠ 107) (v : ℕ) (hv : v < 2 ^ P.W) :
    ECtx P (st.set d v) := by
  have hne : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 107) → i ≠ d := by
    intro i hi e'; subst e'; omega
  have hk : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 107) →
      (st.set d v).w i = st.w i := fun i hi => Function.update_of_ne (hne i hi) _ _
  refine ⟨h.inv_stable st _ (fun i hi => hk i (Or.inl hi)) rfl e.inv, fun i => ?_, e.dlen,
    (hk 16 (by decide)).trans e.w16, (hk 17 (by decide)).trans e.w17,
    (hk 18 (by decide)).trans e.w18, (hk 19 (by decide)).trans e.w19,
    (hk 20 (by decide)).trans e.w20, (hk 64 (by decide)).trans e.w64,
    (hk 65 (by decide)).trans e.w65, (hk 66 (by decide)).trans e.w66,
    (hk 67 (by decide)).trans e.w67, (hk 68 (by decide)).trans e.w68,
    (hk 69 (by decide)).trans e.w69, (hk 107 (by decide)).trans e.w107⟩
  by_cases hi : i = d
  · subst hi; simp [St.set, hv]
  · rw [show (st.set d v).w i = st.w i from Function.update_of_ne hi _ _]; exact e.bound i
theorem outPar_ge (P : EP) (om : OutMap) (y : List Bool)
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base) (Dt : List Bool) (p : ℕ)
    (hpy : y.length ≤ p) : outPar P om Dt p = false := by
  unfold outPar
  rw [decide_eq_false_iff_not]
  rintro ⟨i, s, hi, ha, hlo, hhi, hap, -⟩
  have := (hp.out_lanes i hi ha).2.2
  omega
theorem outPar_eq (P : EP) (om : OutMap) (y : List Bool)
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base) (Dt : List Bool) (i s : ℕ)
    (hi : i < P.C.size P.C.depth) (ha : om.act i = true) (hlo : om.lo i ≤ s) (hhi : s < om.hi i) :
    outPar P om Dt (om.a i + (s - om.lo i)) =
      decide (P.dec Dt (.out P.C.depth i s) % 2 = 1) := by
  unfold outPar
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i', s', hi', ha', hlo', hhi', hap, hpar⟩
    obtain ⟨rfl, rfl⟩ := hp.out_inj i' s' i s hi' ha' hlo' hhi' hi ha hlo hhi hap
    exact hpar
  · intro hpar
    exact ⟨i, s, hi, ha, hlo, hhi, rfl, hpar⟩
theorem modOf_even (C : VC) (W κ : ℕ) (hW : 1 ≤ W) (hκ : 1 ≤ κ) (n : MN) :
    (2 : ℤ) ∣ (modOf C W κ n : ℤ) := by
  have h2 : ∀ m, 1 ≤ m → (2 : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨((2 ^ k : ℕ) : ℤ), by push_cast; ring⟩
  cases n with
  | out ℓ i s => simp only [modOf]; split_ifs <;> [exact h2 κ hκ; exact h2 W hW]
  | hv ℓ i v s => simp only [modOf]; split_ifs <;> [exact h2 κ hκ; exact h2 W hW]
  | g ℓ i => exact h2 W hW
theorem cost_arith (o sc L κ E cD D c1 c2 c4 c5 c6 sb : ℕ) (ho : 10000 ≤ o) (hsc : sc ≤ 2 * o)
    (hsb : sb = 10 ^ 4 * (E + 1) * (cD + (κ + 1) * (L + 2) ^ 2 * sc))
    (hc1 : c1 ≤ 1000 * (L + 2) * sc) (hc2 : c2 ≤ 1000 * (E + 1) * (cD + sc))
    (hc5 : c5 ≤ 1000 * (E + 1) * (cD + sc)) (hc4 : c4 ≤ 2 ^ (D + 2) * (sb + 100 * sc))
    (hc6 : c6 ≤ 2 ^ (D + 2) * (sb + 100 * sc)) :
    c1 + (c2 + (o + (c4 + (c5 + c6)))) ≤
      10 ^ 6 * 2 ^ (D + 2) * (D + 1) * (E + 1) * (cD + (κ + 1) * (L + 1) ^ 2 * o) := by
  set A := 2 ^ (D + 2)
  have hA : 1 ≤ A := Nat.one_le_two_pow
  set R := (κ + 1) * (L + 1) ^ 2 * o
  set K := cD + R
  have hoR : o ≤ R := by
    have : 1 ≤ (κ + 1) * (L + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2)
    calc o = 1 * o := by ring
      _ ≤ (κ + 1) * (L + 1) ^ 2 * o := Nat.mul_le_mul_right _ this
  set N := (E + 1) * K
  have hKN : K ≤ N := Nat.le_mul_of_pos_left _ (by omega)
  have hsb' : sb ≤ 80000 * N := by
    have hL : (L + 2) ^ 2 ≤ 4 * (L + 1) ^ 2 := by nlinarith
    have h1 : (κ + 1) * (L + 2) ^ 2 * sc ≤ 8 * R := by
      calc (κ + 1) * (L + 2) ^ 2 * sc ≤ (κ + 1) * (4 * (L + 1) ^ 2) * (2 * o) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hsc
        _ = 8 * R := by ring
    have h2 : cD + (κ + 1) * (L + 2) ^ 2 * sc ≤ 8 * K := by omega
    rw [hsb]
    calc 10 ^ 4 * (E + 1) * (cD + (κ + 1) * (L + 2) ^ 2 * sc)
        ≤ 10 ^ 4 * (E + 1) * (8 * K) := Nat.mul_le_mul_left _ h2
      _ = 80000 * N := by ring
  have hc4' : c4 ≤ A * (80200 * N) := le_trans hc4 (Nat.mul_le_mul_left _ (by omega))
  have hc6' : c6 ≤ A * (80200 * N) := le_trans hc6 (Nat.mul_le_mul_left _ (by omega))
  have hout : 1000 * (E + 1) * (cD + sc) ≤ 2000 * N := by
    have : cD + sc ≤ 2 * K := by omega
    calc 1000 * (E + 1) * (cD + sc) ≤ 1000 * (E + 1) * (2 * K) := Nat.mul_le_mul_left _ this
      _ = 2000 * N := by ring
  have hc1' : c1 ≤ 4000 * N := by
    have hLo : (L + 2) * o ≤ 2 * R := by
      have h1 : L + 2 ≤ 2 * ((κ + 1) * (L + 1) ^ 2) := by nlinarith
      calc (L + 2) * o ≤ 2 * ((κ + 1) * (L + 1) ^ 2) * o := Nat.mul_le_mul_right _ h1
        _ = 2 * R := by ring
    have : 1000 * (L + 2) * sc ≤ 2000 * ((L + 2) * o) := by
      calc 1000 * (L + 2) * sc ≤ 1000 * (L + 2) * (2 * o) := Nat.mul_le_mul_left _ hsc
        _ = 2000 * ((L + 2) * o) := by ring
    omega
  have hfin : 10 ^ 6 * A * (D + 1) * (E + 1) * K = 10 ^ 6 * (A * (D + 1) * N) := by ring
  rw [hfin]
  have hAM : N ≤ A * N := Nat.le_mul_of_pos_left _ hA
  have hD1 : A * N ≤ A * (D + 1) * N := by
    calc A * N = A * 1 * N := by ring
      _ ≤ A * (D + 1) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e4' : A * (80200 * N) = 80200 * (A * N) := by ring
  rw [e4'] at hc4' hc6'
  have := le_trans hc2 hout
  have := le_trans hc5 hout
  omega
theorem main_correct (x : List Bool) (W S : ℕ) (Inv : St → Prop) (C : VC)
    (iv : ℕ → ℕ → Bool) (om : OutMap) (y : List Bool) (hp : ℕ → ℕ → ℕ) (LS HP κ base cD E : ℕ)
    (ds : Descs)
    (h : EvalHyp x W S Inv C iv om y hp LS HP κ base cD ds.sz ds.nd ds.ed ds.inp ds.out)
    (hE : ∀ ℓ, ℓ ≤ C.depth → levelWork C ℓ ≤ E) (hS : C.depth + 8 ≤ S)
    (st : St) (hInv : Inv st) (hw : ∀ i, st.w i < 2 ^ W) (hstk : st.stk = [])
    (h16 : st.w 16 = C.depth) (h17 : st.w 17 = LS) (h18 : st.w 18 = HP) (h19 : st.w 19 = κ)
    (h20 : st.w 20 = base)
    (hlen : base + evalSpace W C.depth LS HP κ ≤ st.dirty.length)
    (hdl : st.dirty.length < 2 ^ W) :
    ∃ st' c, Run x W S (mainProg ds) st st' c ∧
      st'.dirty = xorPrefix y st.dirty ∧ st'.stk = [] ∧
      (∀ i : Wd, i.val < 40 → st'.w i = st.w i) ∧ (∀ i, st'.w i < 2 ^ W) ∧
      c ≤ evalCost W S C.depth κ E cD := by
  set z := st.dirty with hz
  let P : EP := ⟨x, W, S, Inv, C, iv, LS, HP, κ, base, cD, E, z.length, ds, hp⟩
  have hP : EHyp P :=
    { inv_stable := h.inv_stable, F_eq := h.pure.F_eq, wf := h.pure.wf,
      size_le := h.pure.size_le, hp_le := h.pure.hp_le, hp_disj := h.pure.hp_disj,
      md_dvdW := h.pure.md_dvdW, md_dvdV := h.pure.md_dvdV,
      κ_le := h.pure.κ_le, vec_md := h.pure.vec_md, work := hE, depth_S := hS,
      space := hlen, len_lt := hdl, dSize := h.dSize, dNode := h.dNode, dEdge := h.dEdge,
      dIn := h.dIn }
  have hpure : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base := h.pure
  have hy : y.length ≤ base := h.pure.base_ge
  have hyz : y.length ≤ z.length := by
    omega
  have hκ1 : 1 ≤ κ := h.pure.κ_le.1
  have hW1 : 1 ≤ W := le_trans h.pure.κ_le.1 h.pure.κ_le.2
  have hdvd : DvdOK C W κ := ⟨h.pure.κ_le.2, h.pure.md_dvdW, h.pure.md_dvdV⟩
  have hst := stepProg_spec P hP
  have hin := stepInProg_spec P hP
  obtain ⟨st1, c1, r1, ⟨e1, d1, k1, kk1⟩, hc1⟩ :=
    evSetup_spec P hP st ⟨hInv, hw, rfl, h16, h17, h18, h19, h20⟩
  obtain ⟨st2, c2, r2, ⟨e2, k2, kk2, l2, x2⟩, hc2⟩ :=
    outPass_spec P hP om y hpure h.dOut st1 e1
  set st3 := Op.apply x W st2 (.copy 73 16) with hst3
  have e3 : ECtx P st3 := ECtx.set' hP e2 73 (by decide) (by decide) (by decide) _ (e2.bound 16)
  have h73 : st3.w 73 = C.depth := by
    show (st2.set 73 (st2.w 16)).w 73 = C.depth
    simp only [St.set, Function.update_self]; exact e2.w16
  have kk3 : ∀ i : Wd, i ≠ 73 → st3.w i = st2.w i := fun i hi =>
    Function.update_of_ne hi _ _
  obtain ⟨st4, c4, r4, ⟨g4, f4, e4, s4, kk4⟩, hc4⟩ :=
    runA_spec P hP hst hin false st3 ⟨e3, h73.le, by rw [show st3.stk = st2.stk from rfl, k2, k1, hstk]⟩
  obtain ⟨st5, c5, r5, ⟨e5, k5, kk5, l5, x5⟩, hc5⟩ :=
    outPass_spec P hP om y hpure h.dOut st4 e4
  have h73' : st5.w 73 = C.depth := by
    rw [kk5 73 (Or.inr (Or.inl ⟨by decide, by decide⟩)), kk4 73 (Or.inr (Or.inr (Or.inl rfl))),
      h73]
  obtain ⟨st6, c6, r6, ⟨g6, f6, e6, s6, kk6⟩, hc6⟩ :=
    runA_spec P hP hst hin true st5 ⟨e5, h73'.le, by rw [k5, s4]⟩
  beta_reduce at hc4 hc6
  rw [h73] at g4 hc4
  rw [h73'] at g6 hc6
  set D2 := st2.dirty
  set D4 := st4.dirty
  set D5 := st5.dirty
  set D6 := st6.dirty
  have hD3 : st3.dirty = D2 := rfl
  rw [hD3] at g4 f4
  set μ0 := P.dec z with hμ0
  have x2' : ∀ p, D2.getD p false = xor (z.getD p false) (outPar P om z p) := by
    intro p; rw [x2 p, d1]
  have dec2 : P.dec D2 = μ0 := by
    apply dec_congr P hP
    intro p hp
    rw [x2' p, outPar_ge P om y hpure z p (le_trans hy hp)]; simp
  have dec5 : P.dec D5 = P.dec D4 := by
    apply dec_congr P hP
    intro p hp
    rw [x5 p, outPar_ge P om y hpure D4 p (le_trans hy hp)]; simp
  rw [dec2] at g4
  rw [dec5] at g6
  have hcong : P.cong (P.dec D6) μ0 := by
    have a1 := mcook_cong C iv W κ h.pure.wf hdvd C.depth le_rfl true g4
    rw [mcook_inv C iv h.pure.wf C.depth le_rfl] at a1
    exact mcong_trans C W κ g6 a1
  have hdec6 : P.dec D6 = μ0 :=
    cong_canon_eq P hcong (dec_canon P D6) (dec_canon P z)
  have hpar : ∀ p, xor (outPar P om z p) (outPar P om D4 p) = y.getD p false := by
    intro p
    by_cases hp : p < y.length
    · obtain ⟨i, s, hi, ha, hlo, hhi, rfl⟩ := h.pure.out_cover p hp
      rw [outPar_eq P om y hpure z i s hi ha hlo hhi, outPar_eq P om y hpure D4 i s hi ha hlo hhi,
        h.pure.out_val i s hi ha hlo hhi]
      have hlive : C.Live C.depth i s = true := by
        have := (h.pure.out_lanes i hi ha).2.1
        simp [VC.Live, hi]; omega
      have hc := g4 (.out C.depth i s)
      have hout := mcook_out C iv h.pure.wf μ0 i s hlive
      change P.dec D4 (.out C.depth i s) ≡ mcook C iv C.depth false μ0 (.out C.depth i s)
        [ZMOD (modOf C W κ (.out C.depth i s) : ℤ)] at hc
      rw [hout] at hc
      have h2 := Int.ModEq.of_dvd (modOf_even C W κ hW1 hκ1 _) hc
      unfold Int.ModEq at h2
      have hμ : μ0 (.out C.depth i s) = P.dec z (.out C.depth i s) := rfl
      rw [← hμ]
      generalize P.dec D4 (.out C.depth i s) = b at h2 ⊢
      generalize μ0 (.out C.depth i s) = a at h2 ⊢
      generalize C.valAt iv C.depth i s = v at h2 ⊢
      cases v
      · have h3 : b % 2 = a % 2 := by simpa using h2
        rw [h3]; simp
      · have h3 : b % 2 = (a + 1) % 2 := by simpa using h2
        rcases Int.emod_two_eq_zero_or_one a with ha | ha
        · have : b % 2 = 1 := by omega
          simp [ha, this]
        · have : b % 2 = 0 := by omega
          simp [ha, this]
    · push Not at hp
      rw [outPar_ge P om y hpure z p hp, outPar_ge P om y hpure D4 p hp]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]
  have hT : xorPrefix y z = D6 := by
    have hlT := xorPrefix_length y z hyz
    apply frame_ext P hP
    · refine ⟨?_, fun p hp => ?_⟩
      · rw [f6.1, l5, f4.1, l2, d1, hlT]
      · rw [f6.2 p hp, x5 p, f4.2 p hp, x2' p, xorPrefix_getD y z hyz p, ← hpar p]
        cases z.getD p false <;> cases outPar P om z p <;> cases outPar P om D4 p <;> rfl
    · rw [hdec6]
      apply dec_congr P hP
      intro p hp
      rw [xorPrefix_getD y z hyz p]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_trans hy hp)]
    · exact hlT
  refine ⟨st6, c1 + (c2 + (opCost W S + (c4 + (c5 + c6)))), ?_, hT.symm, s6, ?_, e6.bound, ?_⟩
  · exact Run.seq r1 (Run.seq r2 (Run.seq (Run.op trivial) (Run.seq r4 (Run.seq r5 r6))))
  · intro i hi
    have hi73 : i ≠ 73 := by intro e'; subst e'; simp at hi
    rw [kk6 i (Or.inl hi), kk5 i (Or.inl hi), kk4 i (Or.inl hi), kk3 i hi73, kk2 i (Or.inl hi),
      kk1 i hi]
  · 
    have ho : 10000 ≤ opCost W S := by unfold opCost; omega
    have hsc : P.stepC ≤ 2 * opCost W S := by
      show opCost W S + ctlCost ≤ 2 * opCost W S
      unfold ctlCost; omega
    unfold evalCost
    exact cost_arith (opCost W S) P.stepC (Nat.log 2 W) κ E cD C.depth c1 c2 c4 c5 c6
      P.stepBound ho hsc rfl hc1 hc2 hc5 hc4 hc6
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting
def evalProg (dSize dNode dEdge dIn dOut : Prog) : Prog :=
  EV.mainProg ⟨dSize, dNode, dEdge, dIn, dOut⟩
theorem eval_correct (x : List Bool) (W S : ℕ) (Inv : St → Prop) (C : VC) (iv : ℕ → ℕ → Bool)
    (om : OutMap) (y : List Bool) (hp : ℕ → ℕ → ℕ) (LS HP κ base cD E : ℕ)
    (dSize dNode dEdge dIn dOut : Prog)
    (h : EvalHyp x W S Inv C iv om y hp LS HP κ base cD dSize dNode dEdge dIn dOut)
    (hE : ∀ ℓ, ℓ ≤ C.depth → levelWork C ℓ ≤ E) (hS : C.depth + 8 ≤ S)
    (st : St) (hInv : Inv st) (hw : ∀ i, st.w i < 2 ^ W) (hstk : st.stk = [])
    (h16 : st.w 16 = C.depth) (h17 : st.w 17 = LS) (h18 : st.w 18 = HP) (h19 : st.w 19 = κ)
    (h20 : st.w 20 = base)
    (hlen : base + evalSpace W C.depth LS HP κ ≤ st.dirty.length)
    (hdl : st.dirty.length < 2 ^ W) :
    ∃ st' c, Run x W S (evalProg dSize dNode dEdge dIn dOut) st st' c ∧
      st'.dirty = xorPrefix y st.dirty ∧ st'.stk = [] ∧
      (∀ i : Wd, i.val < 40 → st'.w i = st.w i) ∧ (∀ i, st'.w i < 2 ^ W) ∧
      c ≤ evalCost W S C.depth κ E cD :=
  EV.main_correct x W S Inv C iv om y hp LS HP κ base cD E ⟨dSize, dNode, dEdge, dIn, dOut⟩ h hE hS st
    hInv hw hstk h16 h17 h18 h19 h20 hlen hdl
end CS494S
end


