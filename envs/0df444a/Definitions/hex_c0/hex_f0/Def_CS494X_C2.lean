-- Prove2me | Definitions.hex_c0.hex_f0.Def_CS494X_C2
-- name    : CS494X_C2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:32:26.117817+00:00
-- url     : https://prove2.me/theorems/c0f01ae3-db07-5451-97cf-75a0046256be
-- title:
--   Catalytic sorting machine library, part C2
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

import Definitions.hex_a8.hex_62.Def_CS494X_C1


section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def constL (d : Wd) (c : ℕ) : List Op := .zero d :: incsL d c
theorem incsL_mem {d : Wd} {c : ℕ} {o : Op} (h : o ∈ incsL d c) : o = .inc d := by
  induction c with
  | zero => simp [incsL] at h
  | succ c ih =>
    simp only [incsL, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact ih h
    · exact h
theorem constL_ok (D : Wd → Prop) (d : Wd) (c : ℕ) (hd : D d) : ∀ o ∈ constL d c, OkOp D o := by
  intro o ho
  simp only [constL, List.mem_cons] at ho
  rcases ho with rfl | ho
  · exact hd
  · rw [incsL_mem ho]; exact hd
theorem constL_noStk (d : Wd) (c : ℕ) : (constL d c).all (fun o => !isStk o) = true := by
  simp only [constL, List.all_cons, incsL_noStk, Bool.and_true]; rfl
theorem applyAll_constL (d : Wd) (c : ℕ) (l : List Op) (s : St) (h : c < 2 ^ W) :
    applyAll x W (constL d c ++ l) s = applyAll x W l (s.set d c) := by
  simp only [constL, List.cons_append, applyAll_cons]
  rw [applyAll_append, incsL_apply d c _ (by simp [Op.apply]; exact h)]
  congr 1
  simp only [Op.apply]
  cases s; simp [St.set, Function.update_idem]
structure CD where
  stg : ℕ
  vc : ℕ
  br : ℕ
  k0 : ℕ
  b0 : ℕ
  x0 : ℕ
  k1 : ℕ
  b1 : ℕ
  x1 : ℕ
  sc : ℕ
def bV (c b k g : ℕ) : ℕ :=
  match c with
  | 0 => b
  | 1 => 0
  | 2 => k
  | _ => k - g
def xV (c x' k Q : ℕ) : ℕ :=
  match c with
  | 0 => x'
  | 1 => x' * Q + k
  | 2 => x' + 1 + k
  | 3 => k
  | 4 => x' / Q
  | 5 => k * Q + x'
  | _ => 0
def bP : ℕ → List Op
  | 0 => [.copy 51 56]
  | 1 => [.zero 51]
  | 2 => [.copy 51 42]
  | _ => [.sub 51 42 11]
def xP : ℕ → Prog
  | 0 => opsP [.copy 52 57]
  | 1 => .seq (shL 52 57 9) (opsP [.add 52 52 42])
  | 2 => opsP [.copy 52 57, .inc 52, .add 52 52 42]
  | 3 => opsP [.copy 52 42]
  | 4 => shR 52 57 9
  | 5 => .seq (shL 52 42 9) (opsP [.add 52 52 57])
  | _ => opsP [.zero 52]
def trip (kc bc xc : ℕ) : Prog := .seq (opsP (constL 49 kc ++ bP bc)) (xP xc)
def TrW (i : Wd) : Prop := i = 49 ∨ i = 51 ∨ i = 52 ∨ Jk i
theorem trW_jk : ∀ i, Jk i → TrW i := fun i h => Or.inr (Or.inr (Or.inr h))
def XW (i : Wd) : Prop := i = 52 ∨ Jk i
theorem xW_jk : ∀ i, Jk i → XW i := fun i h => Or.inr h
theorem xP_fw (xc : ℕ) {st : St} (h9 : st.w 9 < W) (h12 : st.w 12 = 2 ^ st.w 9)
    (hx : st.w 57 < 2 ^ W) (hk : st.w 42 < 2 ^ W)
    (hv : xV xc (st.w 57) (st.w 42) (st.w 12) < 2 ^ W) (hC : Cx W st) :
    Fw x W S (xP xc) st (fun s => s.w 52 = xV xc (st.w 57) (st.w 42) (st.w 12) ∧ Frm XW st s)
      (20 * opCost W S) := by
  have hQp : 0 < st.w 12 := by rw [h12]; positivity
  match xc with
  | 0 =>
    refine fw_mono (fw_ops [.copy 52 57] rfl (by simp) st) ?_ (by simp; omega)
    rintro _ rfl
    exact ⟨by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl, frm_ops _ _ (by simp [OkOp, XW]) st⟩
  | 1 =>
    simp only [xV] at hv ⊢
    have hxQ : st.w 57 * 2 ^ st.w 9 < 2 ^ W := by rw [← h12]; omega
    refine fw_mono (c := 16 * opCost W S + opCost W S) ?_ (fun s h => h) (by omega)
    refine fw_seq (shL_c 52 57 9 (by simp [Jk]) hxQ (by omega) hC) ?_
    rintro s1 ⟨a52, h1⟩
    refine fw_mono (fw_ops [.add 52 52 42] rfl (by simp) s1) ?_ (by simp)
    rintro _ rfl
    refine ⟨?_, (frm_jk 52 (by simp [XW]) xW_jk h1).trans (frm_ops _ _ (by simp [OkOp, XW]) s1)⟩
    ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [a52, h1.w 42 (by simp [Jk]), ← h12, Nat.mod_eq_of_lt hv]
  | 2 =>
    simp only [xV] at hv ⊢
    refine fw_mono (fw_ops [.copy 52 57, .inc 52, .add 52 52 42] rfl (by simp) st) ?_ (by simp; omega)
    rintro _ rfl
    refine ⟨?_, frm_ops _ _ (by simp [OkOp, XW]) st⟩
    ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [Nat.mod_eq_of_lt (show st.w 57 + 1 < 2 ^ W by omega), Nat.mod_eq_of_lt hv]
  | 3 =>
    refine fw_mono (fw_ops [.copy 52 42] rfl (by simp) st) ?_ (by simp; omega)
    rintro _ rfl
    exact ⟨by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl, frm_ops _ _ (by simp [OkOp, XW]) st⟩
  | 4 =>
    refine fw_mono (shR_c 52 57 9 (by simp [Jk]) hx (by omega) hC) ?_ (by omega)
    rintro s ⟨h52, hf⟩
    exact ⟨by rw [h52, ← h12]; rfl, frm_jk 52 (by simp [XW]) xW_jk hf⟩
  | 5 =>
    simp only [xV] at hv ⊢
    have hkQ : st.w 42 * 2 ^ st.w 9 < 2 ^ W := by rw [← h12]; omega
    refine fw_mono (c := 16 * opCost W S + opCost W S) ?_ (fun s h => h) (by omega)
    refine fw_seq (shL_c 52 42 9 (by simp [Jk]) hkQ (by omega) hC) ?_
    rintro s1 ⟨a52, h1⟩
    refine fw_mono (fw_ops [.add 52 52 57] rfl (by simp) s1) ?_ (by simp)
    rintro _ rfl
    refine ⟨?_, (frm_jk 52 (by simp [XW]) xW_jk h1).trans (frm_ops _ _ (by simp [OkOp, XW]) s1)⟩
    ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [a52, h1.w 57 (by simp [Jk]), ← h12, Nat.mod_eq_of_lt hv]
  | n + 6 =>
    refine fw_mono (fw_ops [.zero 52] rfl (by simp) st) ?_ (by simp; omega)
    rintro _ rfl
    exact ⟨by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [xV], frm_ops _ _ (by simp [OkOp, XW]) st⟩
theorem trip_fw (kc bc xc : ℕ) {st : St} (h9 : st.w 9 < W) (h12 : st.w 12 = 2 ^ st.w 9)
    (hx : st.w 57 < 2 ^ W) (hk : st.w 42 < 2 ^ W) (hg : st.w 11 < 2 ^ W) (hkc : kc < 2 ^ W)
    (hbc : 3 ≤ bc → st.w 11 ≤ st.w 42)
    (hv : xV xc (st.w 57) (st.w 42) (st.w 12) < 2 ^ W) (hC : Cx W st) :
    Fw x W S (trip kc bc xc) st (fun s => s.w 49 = kc ∧
      s.w 51 = bV bc (st.w 56) (st.w 42) (st.w 11) ∧
      s.w 52 = xV xc (st.w 57) (st.w 42) (st.w 12) ∧ Frm TrW st s)
      ((kc + 2) * opCost W S + 20 * opCost W S) := by
  have hl : (constL 49 kc ++ bP bc).length = kc + 2 := by
    simp only [constL, List.length_append, List.length_cons, incsL_length]
    rcases bc with _ | _ | _ | bc <;> simp [bP]
  unfold trip
  refine fw_seq (fw_mono (fw_ops (constL 49 kc ++ bP bc) (by
      rw [List.all_append, constL_noStk]; rcases bc with _ | _ | _ | bc <;> rfl)
    (by simp [constL]) st) (fun s h => h) (by rw [hl])) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W (constL 49 kc ++ bP bc) st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm TrW st s1 := by
    rw [hs1]
    refine frm_ops _ _ ?_ st
    intro o ho
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · exact constL_ok TrW 49 kc (by simp [TrW]) o ho
    · rcases bc with _ | _ | _ | bc <;> simp [bP] at ho <;> subst ho <;> simp [OkOp, TrW]
  have e0 : s1 = applyAll x W (bP bc) (st.set 49 kc) := by rw [hs1, applyAll_constL _ _ _ _ hkc]
  have a49 : s1.w 49 = kc := by
    rw [e0]; rcases bc with _ | _ | _ | bc <;> simp [bP] <;> ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])) <;> rfl
  have a51 : s1.w 51 = bV bc (st.w 56) (st.w 42) (st.w 11) := by
    rw [e0]
    rcases bc with _ | _ | _ | bc
    · simp only [bP]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
    · simp only [bP]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
    · simp only [bP]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
    · simp only [bP]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact sub_mod_eq (hbc (by omega)) hk
  have p57 : s1.w 57 = st.w 57 := f1.w 57 (by simp [TrW, Jk])
  have p42 : s1.w 42 = st.w 42 := f1.w 42 (by simp [TrW, Jk])
  have p9 : s1.w 9 = st.w 9 := f1.w 9 (by simp [TrW, Jk])
  have p12 : s1.w 12 = st.w 12 := f1.w 12 (by simp [TrW, Jk])
  have C1 : Cx W s1 := hC.frm (by simp [TrW, Jk]) f1
  have hxp := xP_fw (x := x) (S := S) xc (st := s1) (by rw [p9]; exact h9) (by rw [p12, p9]; exact h12)
    (by rw [p57]; exact hx) (by rw [p42]; exact hk) (by rw [p57, p42, p12]; exact hv) C1
  rw [p57, p42, p12] at hxp
  refine fw_mono hxp ?_ le_rfl
  rintro s ⟨h52, hf⟩
  refine ⟨by rw [hf.w 49 (by simp [XW, Jk]), a49], by rw [hf.w 51 (by simp [XW, Jk]), a51], h52,
    f1.trans (hf.mono (fun i hi => by rcases hi with h | h <;> simp [TrW, h]))⟩
def Sc (i : Wd) : Prop := 43 ≤ i.val ∧ i.val < 64 ∧ i.val ≠ 59
theorem sc_trW : ∀ i, TrW i → Sc i := by
  intro i h; simp only [TrW, Jk, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
def SrW (i : Wd) : Prop := (43 ≤ i.val ∧ i.val ≤ 45) ∨ (48 ≤ i.val ∧ i.val ≤ 52) ∨ Jk i
theorem srW_trW : ∀ i, TrW i → SrW i := by
  intro i h; simp only [TrW, Jk, SrW, Fin.ext_iff] at h ⊢; simp at h; omega
theorem sc_srW : ∀ i, SrW i → Sc i := by
  intro i h; simp only [SrW, Jk, Sc] at h ⊢; omega
def brP (br : ℕ) : List Op := if br = 0 then [.eqz 43 42] else [.lt 43 42 11]
def brB (br k g : ℕ) : Bool := if br = 0 then k == 0 else decide (k < g)
def selP (sc : ℕ) : List Op :=
  if sc = 0 then [.zero 44, .zero 45] else if sc = 1 then [.zero 44, .inc 44, .zero 45]
  else [.zero 44, .inc 44, .inc 44, .copy 45 57]
def scC (sc : ℕ) : ℕ := if sc = 0 then 0 else if sc = 1 then 1 else 2
def scL (sc x' : ℕ) : ℕ := if sc = 0 then 0 else if sc = 1 then 0 else x'
def srcP (d : CD) : Prog := .seq (opsP (([.copy 48 53, .copy 50 55] : List Op) ++ brP d.br))
  (.seq (.ite 43 (trip d.k0 d.b0 d.x0) (trip d.k1 d.b1 d.x1)) (opsP (selP d.sc)))
def chK (d : CD) (bt : Bool) : ℕ := if bt then d.k0 else d.k1
def chB (d : CD) (bt : Bool) : ℕ := if bt then d.b0 else d.b1
def chX (d : CD) (bt : Bool) : ℕ := if bt then d.x0 else d.x1
theorem brP_apply (br : ℕ) (s : St) :
    applyAll x W (([.copy 48 53, .copy 50 55] : List Op) ++ brP br) s =
      ((s.set 48 (s.w 53)).set 50 (s.w 55)).set 43
        (if brB br (s.w 42) (s.w 11) then 1 else 0) := by
  unfold brP brB
  by_cases h : br = 0
  · rw [if_pos h, if_pos h]; simp only [List.cons_append, List.nil_append]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); congr 1; simp
  · rw [if_neg h, if_neg h]; simp only [List.cons_append, List.nil_append]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); congr 1; simp
theorem srcP_fw (d : CD) {st : St} (h9 : st.w 9 < W) (h12 : st.w 12 = 2 ^ st.w 9) (hW2 : 2 ≤ W)
    (hx : st.w 57 < 2 ^ W) (hk : st.w 42 < 2 ^ W) (hg : st.w 11 < 2 ^ W)
    (hkc : chK d (brB d.br (st.w 42) (st.w 11)) < 2 ^ W)
    (hbc : 3 ≤ chB d (brB d.br (st.w 42) (st.w 11)) → st.w 11 ≤ st.w 42)
    (hv : xV (chX d (brB d.br (st.w 42) (st.w 11))) (st.w 57) (st.w 42) (st.w 12) < 2 ^ W)
    (hC : Cx W st) :
    Fw x W S (srcP d) st (fun s => s.w 48 = st.w 53 ∧ s.w 50 = st.w 55 ∧
      s.w 49 = chK d (brB d.br (st.w 42) (st.w 11)) ∧
      s.w 51 = bV (chB d (brB d.br (st.w 42) (st.w 11))) (st.w 56) (st.w 42) (st.w 11) ∧
      s.w 52 = xV (chX d (brB d.br (st.w 42) (st.w 11))) (st.w 57) (st.w 42) (st.w 12) ∧
      s.w 44 = scC d.sc ∧ s.w 45 = scL d.sc (st.w 57) ∧ Frm SrW st s)
      (3 * opCost W S + (((max d.k0 d.k1 + 2) * opCost W S + 20 * opCost W S + ctlCost) +
        4 * opCost W S)) := by
  set bt := brB d.br (st.w 42) (st.w 11) with hbt
  have hl : (([.copy 48 53, .copy 50 55] : List Op) ++ brP d.br).length = 3 := by
    unfold brP; split_ifs <;> simp
  unfold srcP
  refine fw_seq (fw_mono (fw_ops (([.copy 48 53, .copy 50 55] : List Op) ++ brP d.br) (by
      unfold brP; split_ifs <;> rfl) (by simp) st) (fun s h => h) (by rw [hl])) ?_
  rintro _ rfl
  rw [brP_apply, ← hbt]
  set s1 := ((st.set 48 (st.w 53)).set 50 (st.w 55)).set 43 (if bt then 1 else 0) with hs1
  have f1 : Frm SrW st s1 := by
    refine ⟨fun i hi => ?_, rfl, rfl, rfl⟩
    have h43 : i ≠ 43 := fun e => hi (by simp [SrW, e])
    have h48 : i ≠ 48 := fun e => hi (by simp [SrW, e])
    have h50 : i ≠ 50 := fun e => hi (by simp [SrW, e])
    simp [hs1, h43, h48, h50]
  have q : ∀ i : Wd, i ≠ 43 → i ≠ 48 → i ≠ 50 → s1.w i = st.w i := by
    intro i h1 h2 h3; simp [hs1, h1, h2, h3]
  have a43 : s1.w 43 % 2 = 1 ↔ bt = true := by
    simp only [hs1, set_w, if_true]; cases bt <;> simp
  have C1 : Cx W s1 := hC.frm (by simp [SrW, Jk]) f1
  have p9 := q 9 (by decide) (by decide) (by decide)
  have p12 := q 12 (by decide) (by decide) (by decide)
  have p57 := q 57 (by decide) (by decide) (by decide)
  have p56 := q 56 (by decide) (by decide) (by decide)
  have p42 := q 42 (by decide) (by decide) (by decide)
  have p11 := q 11 (by decide) (by decide) (by decide)
  have p53 : s1.w 48 = st.w 53 := by simp [hs1]
  have p55 : s1.w 50 = st.w 55 := by simp [hs1]
  set cT := (max d.k0 d.k1 + 2) * opCost W S + 20 * opCost W S
  set Qt : St → Prop := fun s => s.w 48 = st.w 53 ∧ s.w 50 = st.w 55 ∧ s.w 49 = chK d bt ∧
        s.w 51 = bV (chB d bt) (st.w 56) (st.w 42) (st.w 11) ∧
        s.w 52 = xV (chX d bt) (st.w 57) (st.w 42) (st.w 12) ∧ Frm SrW st s with hQt
  have htrip : Fw x W S (trip (chK d bt) (chB d bt) (chX d bt)) s1 Qt cT := by
    refine fw_mono (trip_fw (x := x) (S := S) (chK d bt) (chB d bt) (chX d bt) (st := s1)
      (by rw [p9]; exact h9) (by rw [p12, p9]; exact h12) (by rw [p57]; exact hx)
      (by rw [p42]; exact hk) (by rw [p11]; exact hg) hkc (by rw [p11, p42]; exact hbc)
      (by rw [p57, p42, p12]; exact hv) C1) ?_ ?_
    · rintro s ⟨h49, h51, h52, hf⟩
      rw [p56, p42, p11] at h51; rw [p57, p42, p12] at h52
      refine ⟨?_, ?_, h49, h51, h52, f1.trans (hf.mono srW_trW)⟩
      · rw [hf.w 48 (by simp [TrW, Jk]), p53]
      · rw [hf.w 50 (by simp [TrW, Jk]), p55]
    · have : chK d bt ≤ max d.k0 d.k1 := by unfold chK; split_ifs <;> omega
      have := Nat.mul_le_mul_right (opCost W S) (show chK d bt + 2 ≤ max d.k0 d.k1 + 2 by omega)
      omega
  have hT : Fw x W S (.ite 43 (trip d.k0 d.b0 d.x0) (trip d.k1 d.b1 d.x1)) s1 Qt (cT + ctlCost) := by
    refine fw_ite ?_ ?_
    · intro h1
      have hb : bt = true := a43.mp h1
      have e : trip (chK d bt) (chB d bt) (chX d bt) = trip d.k0 d.b0 d.x0 := by
        rw [hb]; simp [chK, chB, chX]
      rw [e] at htrip; exact htrip
    · intro h0
      have hb : bt = false := by
        cases h : bt
        · rfl
        · have := a43.mpr h; omega
      have e : trip (chK d bt) (chB d bt) (chX d bt) = trip d.k1 d.b1 d.x1 := by
        rw [hb]; simp [chK, chB, chX]
      rw [e] at htrip; exact htrip
  refine fw_seq hT ?_
  rintro s2 ⟨h48, h50, h49, h51, h52, hf2⟩
  have hsel : (selP d.sc).length ≤ 4 := by unfold selP; split_ifs <;> simp
  refine fw_mono (fw_ops (selP d.sc) (by unfold selP; split_ifs <;> rfl)
    (by unfold selP; split_ifs <;> simp) s2) ?_ (Nat.mul_le_mul_right _ hsel)
  rintro _ rfl
  have hW3 : 2 < 2 ^ W := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW2
    omega
  have hf3 : Frm SrW s2 (applyAll x W (selP d.sc) s2) := by
    refine frm_ops _ _ ?_ s2
    intro o ho
    unfold selP at ho
    split_ifs at ho <;> simp at ho <;> rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, SrW]
  have hs57 : s2.w 57 = st.w 57 := hf2.w 57 (by simp [SrW, Jk])
  have m1 : (0 + 1) % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : (1 + 1) % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
  have hsv : ∀ i : Wd, i ≠ 44 → i ≠ 45 → (applyAll x W (selP d.sc) s2).w i = s2.w i := by
    intro i h1 h2; unfold selP; split_ifs <;> ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])) <;> simp [h1, h2]
  refine ⟨by rw [hsv 48 (by decide) (by decide), h48], by rw [hsv 50 (by decide) (by decide), h50],
    by rw [hsv 49 (by decide) (by decide), h49], by rw [hsv 51 (by decide) (by decide), h51],
    by rw [hsv 52 (by decide) (by decide), h52], ?_, ?_, hf2.trans hf3⟩
  · unfold selP scC; split_ifs <;> ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])) <;> simp [m1, m2]
  · unfold selP scL; split_ifs <;> ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])) <;> simp [hs57]
def vP (vc : ℕ) : List Op :=
  if vc = 1 then [.lt 43 57 34] else if vc = 2 then [.lt 43 57 12]
  else if vc = 3 then [.eqz 43 57] else [.lt 43 57 5]
def vB (vc x' P Q Wv : ℕ) : Bool :=
  if vc = 1 then decide (x' < P) else if vc = 2 then decide (x' < Q)
  else if vc = 3 then x' == 0 else decide (x' < Wv)
def cmP (d : CD) : List Op :=
  constL 43 d.stg ++ ([.sub 54 47 43, .eqz 54 54] ++ (vP d.vc ++ [.band 54 54 43]))
def CmW (i : Wd) : Prop := i = 43 ∨ i = 54
theorem band01 (p q : Bool) :
    ((if p then 1 else 0) : ℕ) &&& (if q then 1 else 0) = (p && q).toNat := by
  cases p <;> cases q <;> rfl
theorem band01' (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then 1 else 0) : ℕ) &&& (if B then 1 else 0) = (decide A && decide B).toNat := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]
theorem sub_eqz {a b W : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    (a + (2 ^ W - b)) % 2 ^ W = 0 ↔ a = b := by
  constructor
  · intro h
    rcases Nat.lt_or_ge a b with h1 | h1
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [sub_mod_eq h1 ha] at h; omega
  · rintro rfl; rw [sub_mod_eq le_rfl ha]; simp
theorem cmP_fw (d : CD) {st : St} (hs : d.stg < 2 ^ W) (ht : st.w 47 < 2 ^ W) :
    Fw x W S (opsP (cmP d)) st (fun s =>
      s.w 54 = ((st.w 47 == d.stg) && vB d.vc (st.w 57) (st.w 34) (st.w 12) (st.w 5)).toNat ∧
      Frm CmW st s) ((d.stg + 5) * opCost W S) := by
  have hl : (cmP d).length = d.stg + 5 := by
    simp only [cmP, constL, List.length_append, List.length_cons, incsL_length, vP]
    split_ifs <;> simp <;> omega
  refine fw_mono (fw_ops (cmP d) (by
      simp only [cmP, List.all_append, constL_noStk, vP]; split_ifs <;> rfl)
    (by simp [cmP, constL]) st) ?_ (by rw [hl])
  rintro _ rfl
  refine ⟨?_, frm_ops _ _ ?_ st⟩
  · unfold cmP
    rw [applyAll_constL _ _ _ _ hs]
    simp only [List.cons_append, List.nil_append, vP, vB]
    split_ifs <;> simp only [List.cons_append, List.nil_append] <;> ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])) <;>
      (simp only [sub_eqz ht hs]; rw [band01']; congr 1)
  · intro o ho
    simp only [cmP, List.mem_append] at ho
    rcases ho with ho | ho | ho
    · exact constL_ok _ 43 _ (by simp [CmW]) o ho
    · simp at ho; rcases ho with rfl | rfl <;> simp [OkOp, CmW]
    · simp only [vP] at ho; split_ifs at ho <;> simp at ho <;> rcases ho with rfl | rfl <;>
        simp [OkOp, CmW]
def dfltOut : List Op := [.copy 43 41, .zero 44, .zero 45]
def simpleCase (d : CD) : Prog :=
  .seq (opsP (cmP d)) (.ite 54 (.seq (srcP d) encProg) (opsP dfltOut))
theorem encV_ge (G kc a b x' g X : ℕ) (hg : 1 ≤ g) (hX : 1 ≤ X) :
    kc ≤ encV G kc a b x' g X ∧ x' ≤ encV G kc a b x' g X := by
  unfold encV
  constructor
  · have h1 : kc ≤ (G * 32 + kc) * g := le_trans (by omega) (Nat.le_mul_of_pos_right _ hg)
    have h2 : (G * 32 + kc) * g + a ≤ ((G * 32 + kc) * g + a) * g := Nat.le_mul_of_pos_right _ hg
    have h3 : ((G * 32 + kc) * g + a) * g + b ≤ (((G * 32 + kc) * g + a) * g + b) * X :=
      Nat.le_mul_of_pos_right _ hX
    omega
  · omega
theorem sc_cmW : ∀ i, CmW i → Sc i := by
  intro i h; simp only [CmW, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
theorem sc_enW : ∀ i, EnW i → Sc i := by
  intro i h; simp only [EnW, Jk, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
theorem simpleCase_fw (d : CD) {st : St} (hd : d.stg ≤ 19) (hk0 : d.k0 ≤ 31) (hk1 : d.k1 ≤ 31)
    (ht : st.w 47 < 2 ^ W) (h9 : st.w 9 < W) (h12 : st.w 12 = 2 ^ st.w 9) (hW6 : 6 ≤ W)
    (hx : st.w 57 < 2 ^ W) (hk : st.w 42 < 2 ^ W) (hg : st.w 11 < 2 ^ W)
    (h8 : st.w 8 ≤ W) (h10 : st.w 10 ≤ W) (h11 : st.w 11 = 2 ^ st.w 8)
    (hbc : 3 ≤ chB d (brB d.br (st.w 42) (st.w 11)) → st.w 11 ≤ st.w 42)
    (hE : ((st.w 47 == d.stg) && vB d.vc (st.w 57) (st.w 34) (st.w 12) (st.w 5)) = true →
      encV (st.w 53) (chK d (brB d.br (st.w 42) (st.w 11))) (st.w 55)
        (bV (chB d (brB d.br (st.w 42) (st.w 11))) (st.w 56) (st.w 42) (st.w 11))
        (xV (chX d (brB d.br (st.w 42) (st.w 11))) (st.w 57) (st.w 42) (st.w 12))
        (2 ^ st.w 8) (2 ^ st.w 10) < 2 ^ W)
    (hC : Cx W st) :
    Fw x W S (simpleCase d) st (fun s =>
      s.w 43 = (if ((st.w 47 == d.stg) && vB d.vc (st.w 57) (st.w 34) (st.w 12) (st.w 5)) then
        encV (st.w 53) (chK d (brB d.br (st.w 42) (st.w 11))) (st.w 55)
          (bV (chB d (brB d.br (st.w 42) (st.w 11))) (st.w 56) (st.w 42) (st.w 11))
          (xV (chX d (brB d.br (st.w 42) (st.w 11))) (st.w 57) (st.w 42) (st.w 12))
          (2 ^ st.w 8) (2 ^ st.w 10) else st.w 41) ∧
      s.w 44 = (if ((st.w 47 == d.stg) && vB d.vc (st.w 57) (st.w 34) (st.w 12) (st.w 5)) then
        scC d.sc else 0) ∧
      s.w 45 = (if ((st.w 47 == d.stg) && vB d.vc (st.w 57) (st.w 34) (st.w 12) (st.w 5)) then
        scL d.sc (st.w 57) else 0) ∧ Frm Sc st s) (150 * U W S) := by
  set cmb := (st.w 47 == d.stg) && vB d.vc (st.w 57) (st.w 34) (st.w 12) (st.w 5) with hcmb
  set bt := brB d.br (st.w 42) (st.w 11) with hbt
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hW2 : 2 ≤ W := by omega
  have hWbig : W < 2 ^ W := Nat.lt_two_pow_self
  have hs : d.stg < 2 ^ W := by
    have : 2 ^ 5 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 : ℕ) ^ 5 = 32 := by norm_num
    omega
  have hcost : (d.stg + 5) * opCost W S + ((3 * opCost W S + (((max d.k0 d.k1 + 2) * opCost W S +
      20 * opCost W S + ctlCost) + 4 * opCost W S) + 60 * opCost W S) + ctlCost) ≤ 150 * U W S := by
    have h1 : (d.stg + 5) * opCost W S ≤ 24 * opCost W S := Nat.mul_le_mul_right _ (by omega)
    have h2 : (max d.k0 d.k1 + 2) * opCost W S ≤ 33 * opCost W S :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [U]; omega
  refine fw_mono (fw_seq (cmP_fw (x := x) (S := S) d hs ht) (fun s1 h1 => ?_)) (fun s h => h) hcost
  obtain ⟨a54, f1⟩ := h1
  have q : ∀ i : Wd, i ≠ 43 → i ≠ 54 → s1.w i = st.w i := fun i h1 h2 =>
    f1.w i (by simp only [CmW, not_or]; exact ⟨h1, h2⟩)
  have C1 : Cx W s1 := hC.frm (by simp [CmW]) f1
  have fS1 : Frm Sc st s1 := f1.mono sc_cmW
  refine fw_ite ?_ ?_
  · intro h1
    have hc : cmb = true := by
      rw [a54, ← hcmb] at h1
      cases h : cmb
      · rw [h] at h1; simp at h1
      · rfl
    have hE' := hE hc
    obtain ⟨hkE, hxE⟩ := encV_ge (st.w 53) (chK d bt) (st.w 55)
      (bV (chB d bt) (st.w 56) (st.w 42) (st.w 11)) (xV (chX d bt) (st.w 57) (st.w 42) (st.w 12))
      (2 ^ st.w 8) (2 ^ st.w 10) Nat.one_le_two_pow Nat.one_le_two_pow
    have p9 := q 9 (by decide) (by decide); have p12 := q 12 (by decide) (by decide)
    have p57 := q 57 (by decide) (by decide); have p42 := q 42 (by decide) (by decide)
    have p11 := q 11 (by decide) (by decide); have p53 := q 53 (by decide) (by decide)
    have p55 := q 55 (by decide) (by decide); have p56 := q 56 (by decide) (by decide)
    have p8 := q 8 (by decide) (by decide); have p10 := q 10 (by decide) (by decide)
    have hsrc := srcP_fw (x := x) (S := S) d (st := s1) (by rw [p9]; exact h9)
      (by rw [p12, p9]; exact h12) hW2 (by rw [p57]; exact hx) (by rw [p42]; exact hk)
      (by rw [p11]; exact hg) (by rw [p42, p11, ← hbt]; omega) (by rw [p42, p11]; exact hbc)
      (by rw [p57, p42, p11, p12, ← hbt]; omega) C1
    rw [p53, p55, p42, p11, p56, p57, p12] at hsrc
    refine fw_seq hsrc ?_
    rintro s2 ⟨h48, h50, h49, h51, h52, h44, h45, f2⟩
    have C2 : Cx W s2 := C1.frm (by simp [SrW, Jk]) f2
    have p8' : s2.w 8 = st.w 8 := by rw [f2.w 8 (by simp [SrW, Jk]), p8]
    have p10' : s2.w 10 = st.w 10 := by rw [f2.w 10 (by simp [SrW, Jk]), p10]
    have henc := encProg_fw (x := x) (S := S) (st := s2) (by rw [p8']; exact h8)
      (by rw [p10']; exact h10) (by rw [h48, h49, h50, h51, h52, p8', p10']; exact hE') C2
    rw [h48, h49, h50, h51, h52, p8', p10'] at henc
    refine fw_mono henc ?_ le_rfl
    rintro s3 ⟨h43, f3⟩
    refine ⟨by rw [h43, if_pos hc], by rw [f3.w 44 (by simp [EnW, Jk]), h44, if_pos hc],
      by rw [f3.w 45 (by simp [EnW, Jk]), h45, if_pos hc], fS1.trans ((f2.mono sc_srW).trans
        (f3.mono sc_enW))⟩
  · intro h0
    have hc : cmb = false := by
      rw [a54, ← hcmb] at h0
      cases h : cmb
      · rfl
      · rw [h] at h0; simp at h0
    refine fw_mono (fw_ops dfltOut rfl (by simp [dfltOut]) s1) ?_ (by simp [dfltOut]; omega)
    rintro _ rfl
    refine ⟨?_, ?_, ?_, fS1.trans (frm_ops _ _ (by simp [dfltOut, OkOp, Sc]) s1)⟩
    · unfold dfltOut; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [q 41 (by decide) (by decide), if_neg (by simp [hc])]
    · unfold dfltOut; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [if_neg (by simp [hc])]
    · unfold dfltOut; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [if_neg (by simp [hc])]
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def kaProg : Prog :=
  .seq (shL 51 53 8) (.seq (opsP [.add 51 51 52]) (.seq wireProg (.seq (shR 48 51 8)
    (opsP [.copy 50 51, .copy 43 11, .dec 43, .band 50 50 43, .zero 49, .zero 51, .copy 52 57,
      .zero 44, .zero 45]))))
theorem sc_jk : ∀ i, Jk i → Sc i := by intro i h; simp only [Jk, Sc] at h ⊢; omega
theorem sc_wiW : ∀ i, WiW i → Sc i := by
  intro i h; simp only [WiW, Jk, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
theorem kaProg_fw (K : ℕ) {st : St} (h8 : 4 ≤ st.w 8) (h11 : st.w 11 = 2 ^ st.w 8)
    (hj : st.w 46 < 4 ^ K)
    (hpos : st.w 53 * 2 ^ st.w 8 + st.w 52 < 2 ^ Net.cs (st.w 8) K)
    (hKW : Net.cs (st.w 8) K + 1 < W) (hC : Cx W st) :
    Fw x W S kaProg st (fun s =>
      s.w 48 = Net.wire (st.w 8) K (st.w 46) (st.w 53 * 2 ^ st.w 8 + st.w 52) / 2 ^ st.w 8 ∧
      s.w 49 = 0 ∧
      s.w 50 = Net.wire (st.w 8) K (st.w 46) (st.w 53 * 2 ^ st.w 8 + st.w 52) % 2 ^ st.w 8 ∧
      s.w 51 = 0 ∧ s.w 52 = st.w 57 ∧ s.w 44 = 0 ∧ s.w 45 = 0 ∧ Frm Sc st s)
      ((K + 2) * (K + 2) * (101 * U W S) + 50 * opCost W S) := by
  set r := Net.wire (st.w 8) K (st.w 46) (st.w 53 * 2 ^ (st.w 8) + st.w 52) with hr
  have hc0K : (st.w 8) ≤ Net.cs (st.w 8) K := Net.cs_ge (st.w 8) K
  have hKpow : 2 ^ Net.cs (st.w 8) K < 2 ^ W := two_pow_lt (by omega)
  have hrlt : r < 2 ^ Net.cs (st.w 8) K := Net.wire_lt (st.w 8) K _ _ h8 hj hpos
  refine fw_mono (c := 16 * opCost W S + (opCost W S + ((K + 2) * (K + 2) * (101 * U W S) +
    (16 * opCost W S + 9 * opCost W S)))) ?_ (fun s h => h) (by omega)
  unfold kaProg
  refine fw_seq (shL_c 51 53 8 (by simp [Jk]) (by omega) (by omega) hC) ?_
  rintro s1 ⟨a51, h1⟩
  have f1 : Frm Sc st s1 := h1.mono (fun i hi => by
    rcases hi with h | h
    · subst h; simp [Sc]
    · exact sc_jk i h)
  refine fw_seq (fw_mono (fw_ops [.add 51 51 52] rfl (by simp) s1) (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W [.add 51 51 52] s1 := ⟨_, rfl⟩
  rw [← hs2]
  have b51 : s2.w 51 = st.w 53 * 2 ^ (st.w 8) + st.w 52 := by
    rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [a51, h1.w 52 (by simp [Jk]), Nat.mod_eq_of_lt (by omega)]
  have q2 : ∀ i : Wd, ¬ Jk i → i ≠ 51 → s2.w i = st.w i := by
    intro i h0 h5; rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [h5]; exact h1.w i (by simp [h0, h5])
  have f2 : Frm Sc st s2 := f1.trans (by rw [hs2]; exact frm_ops _ _ (by simp [OkOp, Sc]) s1)
  have C2 : Cx W s2 := hC.frm (by simp [Sc]) f2
  have p8 : s2.w 8 = (st.w 8) := q2 8 (by simp [Jk]) (by decide)
  have p46 : s2.w 46 = st.w 46 := q2 46 (by simp [Jk]) (by decide)
  have hw := wireProg_fw (x := x) (S := S) K (st := s2) (by rw [p8]; exact h8)
    (by rw [p46]; exact hj) (by rw [p8, b51]; exact hpos) (by rw [p8]; exact hKW) C2
  rw [p8, p46, b51] at hw
  refine fw_seq hw ?_
  rintro s3 ⟨c51, h3⟩
  have p57 : s3.w 57 = st.w 57 := by
    rw [h3.w 57 (by simp [WiW, Jk]), q2 57 (by simp [Jk]) (by decide)]
  have p8' : s3.w 8 = (st.w 8) := by rw [h3.w 8 (by simp [WiW, Jk]), p8]
  have p11 : s3.w 11 = 2 ^ (st.w 8) := by
    rw [h3.w 11 (by simp [WiW, Jk]), q2 11 (by simp [Jk]) (by decide), h11]
  have C3 : Cx W s3 := C2.frm (by simp [WiW, Jk]) h3
  refine fw_seq (shR_c 48 51 8 (by simp [Jk]) (by rw [c51]; omega) (by rw [p8']; omega) C3) ?_
  rintro s4 ⟨d48, h4⟩
  rw [c51, p8'] at d48
  have d51 : s4.w 51 = r := by rw [h4.w 51 (by simp [Jk]), c51]
  have d57 : s4.w 57 = st.w 57 := by rw [h4.w 57 (by simp [Jk]), p57]
  have d11 : s4.w 11 = 2 ^ (st.w 8) := by rw [h4.w 11 (by simp [Jk]), p11]
  refine fw_mono (fw_ops [.copy 50 51, .copy 43 11, .dec 43, .band 50 50 43, .zero 49, .zero 51,
    .copy 52 57, .zero 44, .zero 45] rfl (by simp) s4) ?_ (by simp)
  rintro _ rfl
  refine ⟨by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d48, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), ?_, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d57, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), ?_⟩
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [d51, d11, mask_eq _ _ W (by omega)]
  · refine f2.trans ((h3.mono sc_wiW).trans ((h4.mono (fun i hi => by
      rcases hi with h | h
      · subst h; simp [Sc]
      · exact sc_jk i h)).trans (frm_ops _ _ (by simp [OkOp, Sc]) s4)))
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def kaE : Prog := .seq kaProg encProg
def kaV (K c0 lx j G a'' x' : ℕ) : ℕ :=
  encV (Net.wire c0 K j (G * 2 ^ c0 + a'') / 2 ^ c0) 0 (Net.wire c0 K j (G * 2 ^ c0 + a'') % 2 ^ c0)
    0 x' (2 ^ c0) (2 ^ lx)
def KC (K W S : ℕ) : ℕ := (K + 2) * (K + 2) * (101 * U W S) + 110 * opCost W S
theorem kaE_fw (K : ℕ) {st : St} (h8 : 4 ≤ st.w 8) (h8W : st.w 8 ≤ W) (h10 : st.w 10 ≤ W)
    (h11 : st.w 11 = 2 ^ st.w 8) (hj : st.w 46 < 4 ^ K)
    (hpos : st.w 53 * 2 ^ st.w 8 + st.w 52 < 2 ^ Net.cs (st.w 8) K)
    (hKW : Net.cs (st.w 8) K + 1 < W)
    (hE : ∀ r < 2 ^ Net.cs (st.w 8) K,
      encV (r / 2 ^ st.w 8) 0 (r % 2 ^ st.w 8) 0 (st.w 57) (2 ^ st.w 8) (2 ^ st.w 10) < 2 ^ W)
    (hC : Cx W st) :
    Fw x W S kaE st (fun s =>
      s.w 43 = kaV K (st.w 8) (st.w 10) (st.w 46) (st.w 53) (st.w 52) (st.w 57) ∧
      s.w 44 = 0 ∧ s.w 45 = 0 ∧ Frm Sc st s) (KC K W S) := by
  refine fw_mono (c := ((K + 2) * (K + 2) * (101 * U W S) + 50 * opCost W S) + 60 * opCost W S)
    (fw_seq (kaProg_fw K h8 h11 hj hpos hKW hC) ?_) (fun s h => h) (by unfold KC; omega)
  rintro s1 ⟨a48, a49, a50, a51, a52, a44, a45, f1⟩
  have p8 : s1.w 8 = st.w 8 := f1.w 8 (by simp [Sc])
  have p10 : s1.w 10 = st.w 10 := f1.w 10 (by simp [Sc])
  have C1 : Cx W s1 := hC.frm (by simp [Sc]) f1
  have hr := Net.wire_lt (st.w 8) K (st.w 46) _ h8 hj hpos
  have he := encProg_fw (x := x) (S := S) (st := s1) (by rw [p8]; exact h8W) (by rw [p10]; exact h10)
    (by rw [a48, a49, a50, a51, a52, p8, p10]; exact hE _ hr) C1
  refine fw_mono he ?_ le_rfl
  rintro s2 ⟨b43, f2⟩
  refine ⟨by rw [b43, a48, a49, a50, a51, a52, p8, p10]; rfl,
    by rw [f2.w 44 (by simp [EnW, Jk]), a44], by rw [f2.w 45 (by simp [EnW, Jk]), a45],
    f1.trans (f2.mono sc_enW)⟩
def t1P : List Op := [.zero 43, .inc 43, .sub 44 47 43, .eqz 44 44]
def t19P : List Op := constL 44 19 ++ [.sub 44 47 44, .eqz 44 44]
def s19P : List Op :=
  constL 49 26 ++ [.copy 48 53, .copy 50 42, .copy 51 55, .copy 52 57, .zero 44, .zero 45]
def case0 : Prog :=
  .seq (opsP [.lt 54 57 34, .eqz 44 56, .band 54 54 44]) (.ite 54
    (.seq (opsP t1P) (.ite 44 (.seq (opsP [.copy 52 55]) kaE)
      (.seq (opsP t19P) (.ite 44 (.seq (opsP s19P) encProg) (opsP dfltOut)))))
    (opsP dfltOut))
theorem dflt_fw {st : St} :
    Fw x W S (opsP dfltOut) st (fun s => s.w 43 = st.w 41 ∧ s.w 44 = 0 ∧ s.w 45 = 0 ∧
      Frm Sc st s) (3 * opCost W S) := by
  refine fw_mono (fw_ops dfltOut rfl (by simp [dfltOut]) st) ?_ (by simp [dfltOut])
  rintro _ rfl
  exact ⟨by unfold dfltOut; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), by unfold dfltOut; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), by unfold dfltOut; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])),
    frm_ops _ _ (by simp [dfltOut, OkOp, Sc]) st⟩
theorem one_lt_pw (h : 1 ≤ W) : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
theorem const_lt (c : ℕ) (hW : 6 ≤ W) (hc : c < 64) : c < 2 ^ W := by
  have : 2 ^ 6 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have : (2 : ℕ) ^ 6 = 64 := by norm_num
  omega
theorem ite01_mod (A : Prop) [Decidable A] : ((if A then 1 else 0 : ℕ) % 2 = 1) ↔ A := by
  by_cases h : A <;> simp [h]
theorem band01_mod (A B : Prop) [Decidable A] [Decidable B] :
    (((if A then 1 else 0 : ℕ) &&& (if B then 1 else 0)) % 2 = 1) ↔ A ∧ B := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]
theorem case0_fw (K : ℕ) {st : St} (hW6 : 6 ≤ W) (h8 : 4 ≤ st.w 8) (h8W : st.w 8 ≤ W)
    (h10 : st.w 10 ≤ W) (h11 : st.w 11 = 2 ^ st.w 8) (hj : st.w 46 < 4 ^ K)
    (hpos : st.w 53 * 2 ^ st.w 8 + st.w 55 < 2 ^ Net.cs (st.w 8) K)
    (hKW : Net.cs (st.w 8) K + 1 < W)
    (hE : ∀ r < 2 ^ Net.cs (st.w 8) K,
      encV (r / 2 ^ st.w 8) 0 (r % 2 ^ st.w 8) 0 (st.w 57) (2 ^ st.w 8) (2 ^ st.w 10) < 2 ^ W)
    (hE19 : st.w 56 = 0 → st.w 57 < st.w 34 → st.w 47 = 19 →
      encV (st.w 53) 26 (st.w 42) (st.w 55) (st.w 57) (2 ^ st.w 8) (2 ^ st.w 10) < 2 ^ W)
    (ht : st.w 47 < 2 ^ W) (hC : Cx W st) :
    Fw x W S case0 st (fun s =>
      s.w 43 = (if st.w 56 = 0 ∧ st.w 57 < st.w 34 then
        (if st.w 47 = 1 then kaV K (st.w 8) (st.w 10) (st.w 46) (st.w 53) (st.w 55) (st.w 57)
         else if st.w 47 = 19 then
          encV (st.w 53) 26 (st.w 42) (st.w 55) (st.w 57) (2 ^ st.w 8) (2 ^ st.w 10)
         else st.w 41) else st.w 41) ∧
      s.w 44 = 0 ∧ s.w 45 = 0 ∧ Frm Sc st s) (KC K W S + 200 * U W S) := by
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have h1W : 1 < 2 ^ W := one_lt_pw (by omega)
  have h19 : 19 < 2 ^ W := const_lt 19 hW6 (by norm_num)
  have h26 : 26 < 2 ^ W := const_lt 26 hW6 (by norm_num)
  refine fw_mono (c := 3 * opCost W S + ((4 * opCost W S + ((opCost W S + KC K W S) + 100 * U W S
    + ctlCost)) + ctlCost)) ?_ (fun s h => h) (by simp only [U]; omega)
  unfold case0
  refine fw_seq (fw_ops [.lt 54 57 34, .eqz 44 56, .band 54 54 44] rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.lt 54 57 34, .eqz 44 56, .band 54 54 44] st :=
    ⟨_, rfl⟩
  rw [← hs1]
  have q1 : ∀ i : Wd, i ≠ 44 → i ≠ 54 → s1.w i = st.w i := by
    intro i a b; rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a, b]
  have v54 : s1.w 54 % 2 = 1 ↔ st.w 57 < st.w 34 ∧ st.w 56 = 0 := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact band01_mod _ _
  have f1 : Frm Sc st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, Sc]) st
  have C1 : Cx W s1 := hC.frm (by simp [Sc]) f1
  refine fw_ite ?_ ?_
  · intro hc1
    have hcm := v54.mp hc1
    refine fw_seq (fw_ops t1P rfl (by simp [t1P]) s1) ?_
    rintro _ rfl
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W t1P s1 := ⟨_, rfl⟩
    rw [← hs2]
    have q2 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 54 → s2.w i = st.w i := by
      intro i a b c; rw [hs2]; unfold t1P; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a, b]; exact q1 i b c
    have v44 : s2.w 44 % 2 = 1 ↔ st.w 47 = 1 := by
      rw [hs2]; unfold t1P; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      rw [q1 47 (by decide) (by decide), Nat.mod_eq_of_lt h1W, ite01_mod, sub_eqz ht h1W]
    have f2 : Frm Sc st s2 := f1.trans (by rw [hs2]; exact frm_ops _ _ (by simp [t1P, OkOp, Sc]) s1)
    have C2 : Cx W s2 := hC.frm (by simp [Sc]) f2
    refine fw_ite ?_ ?_
    · intro hc2
      have ht1 := v44.mp hc2
      refine fw_mono (c := opCost W S + KC K W S)
        (fw_seq (fw_mono (c' := opCost W S) (fw_ops [.copy 52 55] rfl (by simp) s2) (fun s h => h)
        (by simp)) ?_) (fun s h => h) (by omega)
      rintro _ rfl
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.copy 52 55] s2 := ⟨_, rfl⟩
      rw [← hs3]
      have q3 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 52 → i ≠ 54 → s3.w i = st.w i := by
        intro i a b c d; rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [c]; exact q2 i a b d
      have b52 : s3.w 52 = st.w 55 := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact q2 55 (by decide) (by decide) (by decide)
      have f3 : Frm Sc st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, Sc]) s2)
      have C3 : Cx W s3 := hC.frm (by simp [Sc]) f3
      have e8 := q3 8 (by decide) (by decide) (by decide) (by decide)
      have e10 := q3 10 (by decide) (by decide) (by decide) (by decide)
      have e11 := q3 11 (by decide) (by decide) (by decide) (by decide)
      have e46 := q3 46 (by decide) (by decide) (by decide) (by decide)
      have e53 := q3 53 (by decide) (by decide) (by decide) (by decide)
      have e57 := q3 57 (by decide) (by decide) (by decide) (by decide)
      have hk := kaE_fw (x := x) (S := S) K (st := s3) (by rw [e8]; exact h8) (by rw [e8]; exact h8W)
        (by rw [e10]; exact h10) (by rw [e11, e8]; exact h11) (by rw [e46]; exact hj)
        (by rw [e53, e8, b52]; exact hpos) (by rw [e8]; exact hKW)
        (by rw [e8, e10, e57]; exact hE) C3
      refine fw_mono hk ?_ (by omega)
      rintro s4 ⟨c43, c44, c45, f4⟩
      refine ⟨?_, c44, c45, f3.trans f4⟩
      rw [c43, e8, e10, e46, e53, b52, e57, if_pos ⟨hcm.2, hcm.1⟩, if_pos ht1]
    · intro hc2
      have ht1 : st.w 47 ≠ 1 := fun h => by have := v44.mpr h; omega
      refine fw_mono (c := 22 * opCost W S + (100 * U W S + ctlCost))
        (fw_seq (fw_mono (fw_ops t19P (by simp only [t19P, List.all_append, constL_noStk, Bool.true_and]; rfl) (by
          simp [t19P, constL]) s2) (fun s h => h) (by simp [t19P, constL, incsL_length])) ?_)
        (fun s h => h) (by unfold KC; simp only [U]; omega)
      rintro _ rfl
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W t19P s2 := ⟨_, rfl⟩
      rw [← hs3]
      have q3 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 54 → s3.w i = st.w i := by
        intro i a b c; rw [hs3]; unfold t19P; rw [applyAll_constL _ _ _ _ h19]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
        simp [b]; exact q2 i a b c
      have v44' : s3.w 44 % 2 = 1 ↔ st.w 47 = 19 := by
        rw [hs3]; unfold t19P; rw [applyAll_constL _ _ _ _ h19]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
        rw [q2 47 (by decide) (by decide) (by decide), ite01_mod, sub_eqz ht h19]
      have f3 : Frm Sc st s3 := f2.trans (by
        rw [hs3]; exact frm_ops _ _ (by
          intro o ho; simp only [t19P, List.mem_append] at ho
          rcases ho with ho | ho
          · exact constL_ok _ 44 _ (by simp [Sc]) o ho
          · simp at ho; rcases ho with rfl | rfl <;> simp [OkOp, Sc]) s2)
      have C3 : Cx W s3 := hC.frm (by simp [Sc]) f3
      refine fw_ite ?_ ?_
      · intro hc3
        have ht19 := v44'.mp hc3
        refine fw_mono (c := 33 * opCost W S + 60 * opCost W S)
          (fw_seq (fw_mono (fw_ops s19P (by simp only [s19P, List.all_append, constL_noStk, Bool.true_and]; rfl) (by
            simp [s19P, constL]) s3) (fun s h => h) (by simp [s19P, constL, incsL_length])) ?_)
          (fun s h => h) (by simp only [U]; omega)
        rintro _ rfl
        obtain ⟨s4, hs4⟩ : ∃ s4, s4 = applyAll x W s19P s3 := ⟨_, rfl⟩
        rw [← hs4]
        have q4 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 48 → i ≠ 49 → i ≠ 50 → i ≠ 51 →
            i ≠ 52 → i ≠ 54 → s4.w i = st.w i := by
          intro i a b c d e f g h k; rw [hs4]; unfold s19P; rw [applyAll_constL _ _ _ _ h26]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
          simp [b, c, d, e, f, g, h]; exact q3 i a b k
        have g4 : s4.w 48 = st.w 53 ∧ s4.w 49 = 26 ∧ s4.w 50 = st.w 42 ∧ s4.w 51 = st.w 55 ∧
            s4.w 52 = st.w 57 ∧ s4.w 44 = 0 ∧ s4.w 45 = 0 := by
          rw [hs4]; unfold s19P; rw [applyAll_constL _ _ _ _ h26]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])) <;>
            exact q3 _ (by decide) (by decide) (by decide)
        obtain ⟨g48, g49, g50, g51, g52, g44, g45⟩ := g4
        have f4 : Frm Sc st s4 := f3.trans (by
          rw [hs4]; exact frm_ops _ _ (by
            intro o ho; simp only [s19P, List.mem_append] at ho
            rcases ho with ho | ho
            · exact constL_ok _ 49 _ (by simp [Sc]) o ho
            · simp at ho
              rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [OkOp, Sc]) s3)
        have C4 : Cx W s4 := hC.frm (by simp [Sc]) f4
        have e8 := q4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
        have e10 := q4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
        have he := encProg_fw (x := x) (S := S) (st := s4) (by rw [e8]; exact h8W)
          (by rw [e10]; exact h10)
          (by rw [g48, g49, g50, g51, g52, e8, e10]; exact hE19 hcm.2 hcm.1 ht19) C4
        refine fw_mono he ?_ le_rfl
        rintro s5 ⟨c43, f5⟩
        refine ⟨?_, by rw [f5.w 44 (by simp [EnW, Jk]), g44], by rw [f5.w 45 (by simp [EnW, Jk]), g45],
          f4.trans (f5.mono sc_enW)⟩
        rw [c43, g48, g49, g50, g51, g52, e8, e10, if_pos ⟨hcm.2, hcm.1⟩, if_neg ht1, if_pos ht19]
      · intro hc3
        have ht19 : st.w 47 ≠ 19 := fun h => by have := v44'.mpr h; omega
        refine fw_mono dflt_fw ?_ (by simp only [U]; omega)
        rintro s4 ⟨c43, c44, c45, f4⟩
        refine ⟨?_, c44, c45, f3.trans f4⟩
        rw [c43, q3 41 (by decide) (by decide) (by decide), if_pos ⟨hcm.2, hcm.1⟩, if_neg ht1,
          if_neg ht19]
  · intro hc1
    have hcm : ¬ (st.w 56 = 0 ∧ st.w 57 < st.w 34) := fun h => by
      have := v54.mpr ⟨h.2, h.1⟩; omega
    refine fw_mono dflt_fw ?_ (by simp only [U]; omega)
    rintro s4 ⟨c43, c44, c45, f4⟩
    refine ⟨?_, c44, c45, f1.trans f4⟩
    rw [c43, q1 41 (by decide) (by decide), if_neg hcm]
def case1 : Prog :=
  .seq (opsP [.lt 54 57 34]) (.ite 54
    (.seq (opsP t1P) (.ite 44 (.seq (opsP [.eqz 43 42])
        (.seq (.ite 43 (opsP [.copy 52 55]) (opsP [.copy 52 56])) kaE)) (opsP dfltOut)))
    (opsP dfltOut))
theorem case1_fw (K : ℕ) {st : St} (hW6 : 6 ≤ W) (h8 : 4 ≤ st.w 8) (h8W : st.w 8 ≤ W)
    (h10 : st.w 10 ≤ W) (h11 : st.w 11 = 2 ^ st.w 8) (hj : st.w 46 < 4 ^ K)
    (hposA : st.w 53 * 2 ^ st.w 8 + st.w 55 < 2 ^ Net.cs (st.w 8) K)
    (hposB : st.w 53 * 2 ^ st.w 8 + st.w 56 < 2 ^ Net.cs (st.w 8) K)
    (hKW : Net.cs (st.w 8) K + 1 < W)
    (hE : ∀ r < 2 ^ Net.cs (st.w 8) K,
      encV (r / 2 ^ st.w 8) 0 (r % 2 ^ st.w 8) 0 (st.w 57) (2 ^ st.w 8) (2 ^ st.w 10) < 2 ^ W)
    (ht : st.w 47 < 2 ^ W) (hC : Cx W st) :
    Fw x W S case1 st (fun s =>
      s.w 43 = (if st.w 57 < st.w 34 then
        (if st.w 47 = 1 then kaV K (st.w 8) (st.w 10) (st.w 46) (st.w 53)
          (if st.w 42 = 0 then st.w 55 else st.w 56) (st.w 57)
         else st.w 41) else st.w 41) ∧
      s.w 44 = 0 ∧ s.w 45 = 0 ∧ Frm Sc st s) (KC K W S + 200 * U W S) := by
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have h1W : 1 < 2 ^ W := one_lt_pw (by omega)
  refine fw_mono (c := opCost W S + ((4 * opCost W S + ((2 * opCost W S + ctlCost + KC K W S)
    + ctlCost)) + ctlCost)) ?_ (fun s h => h) (by simp only [U]; omega)
  unfold case1
  refine fw_seq (fw_mono (c' := opCost W S) (fw_ops [.lt 54 57 34] rfl (by simp) st)
    (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.lt 54 57 34] st := ⟨_, rfl⟩
  rw [← hs1]
  have q1 : ∀ i : Wd, i ≠ 54 → s1.w i = st.w i := by
    intro i a; rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a]
  have v54 : s1.w 54 % 2 = 1 ↔ st.w 57 < st.w 34 := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact ite01_mod _
  have f1 : Frm Sc st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, Sc]) st
  refine fw_ite ?_ ?_
  · intro hc1
    have hcm := v54.mp hc1
    refine fw_seq (fw_ops t1P rfl (by simp [t1P]) s1) ?_
    rintro _ rfl
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W t1P s1 := ⟨_, rfl⟩
    rw [← hs2]
    have q2 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 54 → s2.w i = st.w i := by
      intro i a b c; rw [hs2]; unfold t1P; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a, b]; exact q1 i c
    have v44 : s2.w 44 % 2 = 1 ↔ st.w 47 = 1 := by
      rw [hs2]; unfold t1P; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      rw [q1 47 (by decide), Nat.mod_eq_of_lt h1W, ite01_mod, sub_eqz ht h1W]
    have f2 : Frm Sc st s2 := f1.trans (by rw [hs2]; exact frm_ops _ _ (by simp [t1P, OkOp, Sc]) s1)
    refine fw_ite ?_ ?_
    · intro hc2
      have ht1 := v44.mp hc2
      refine fw_mono (c := opCost W S + ((opCost W S + ctlCost) + KC K W S)) (fw_seq
        (fw_mono (c' := opCost W S) (fw_ops [.eqz 43 42] rfl (by simp) s2)
        (fun s h => h) (by simp)) ?_) (fun s h => h) (by omega)
      rintro _ rfl
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.eqz 43 42] s2 := ⟨_, rfl⟩
      rw [← hs3]
      have q3 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 54 → s3.w i = st.w i := by
        intro i a b c; rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a]; exact q2 i a b c
      have v43 : s3.w 43 % 2 = 1 ↔ st.w 42 = 0 := by
        rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [q2 42 (by decide) (by decide) (by decide), ite01_mod]
      have f3 : Frm Sc st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, Sc]) s2)
      refine fw_seq (Q1 := fun s => s.w 52 = (if st.w 42 = 0 then st.w 55 else st.w 56) ∧
        (∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 52 → i ≠ 54 → s.w i = st.w i) ∧ Frm Sc st s)
        (c1 := opCost W S + ctlCost) (fw_ite ?_ ?_) ?_
      · intro hk
        have hk0 := v43.mp hk
        refine fw_mono (fw_ops [.copy 52 55] rfl (by simp) s3) ?_ (by simp)
        rintro _ rfl
        refine ⟨?_, ?_, f3.trans (frm_ops _ _ (by simp [OkOp, Sc]) s3)⟩
        · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [if_pos hk0]; exact q3 55 (by decide) (by decide) (by decide)
        · intro i a b c d; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [c]; exact q3 i a b d
      · intro hk
        have hk0 : st.w 42 ≠ 0 := fun h => by have := v43.mpr h; omega
        refine fw_mono (fw_ops [.copy 52 56] rfl (by simp) s3) ?_ (by simp)
        rintro _ rfl
        refine ⟨?_, ?_, f3.trans (frm_ops _ _ (by simp [OkOp, Sc]) s3)⟩
        · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [if_neg hk0]; exact q3 56 (by decide) (by decide) (by decide)
        · intro i a b c d; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [c]; exact q3 i a b d
      rintro s4 ⟨b52, q4, f4⟩
      have C4 : Cx W s4 := hC.frm (by simp [Sc]) f4
      have e8 := q4 8 (by decide) (by decide) (by decide) (by decide)
      have e10 := q4 10 (by decide) (by decide) (by decide) (by decide)
      have e11 := q4 11 (by decide) (by decide) (by decide) (by decide)
      have e46 := q4 46 (by decide) (by decide) (by decide) (by decide)
      have e53 := q4 53 (by decide) (by decide) (by decide) (by decide)
      have e57 := q4 57 (by decide) (by decide) (by decide) (by decide)
      have hpos : st.w 53 * 2 ^ st.w 8 + (if st.w 42 = 0 then st.w 55 else st.w 56) <
          2 ^ Net.cs (st.w 8) K := by split_ifs <;> assumption
      have hk := kaE_fw (x := x) (S := S) K (st := s4) (by rw [e8]; exact h8) (by rw [e8]; exact h8W)
        (by rw [e10]; exact h10) (by rw [e11, e8]; exact h11) (by rw [e46]; exact hj)
        (by rw [e53, e8, b52]; exact hpos) (by rw [e8]; exact hKW)
        (by rw [e8, e10, e57]; exact hE) C4
      refine fw_mono hk ?_ le_rfl
      rintro s5 ⟨c43, c44, c45, f5⟩
      refine ⟨?_, c44, c45, f4.trans f5⟩
      rw [c43, e8, e10, e46, e53, b52, e57, if_pos hcm, if_pos ht1]
    · intro hc2
      have ht1 : st.w 47 ≠ 1 := fun h => by have := v44.mpr h; omega
      refine fw_mono dflt_fw ?_ (by unfold KC; simp only [U]; omega)
      rintro s4 ⟨c43, c44, c45, f4⟩
      refine ⟨?_, c44, c45, f2.trans f4⟩
      rw [c43, q2 41 (by decide) (by decide) (by decide), if_pos hcm, if_neg ht1]
  · intro hc1
    have hcm : ¬ st.w 57 < st.w 34 := fun h => by have := v54.mpr h; omega
    refine fw_mono dflt_fw ?_ (by unfold KC; simp only [U]; omega)
    rintro s4 ⟨c43, c44, c45, f4⟩
    refine ⟨?_, c44, c45, f1.trans f4⟩
    rw [c43, q1 41 (by decide), if_neg hcm]
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.Sort CatalyticSorting494.Sorting
def tbl : ℕ → CD
  | 2 => ⟨2, 1, 0, 1, 0, 0, 1, 0, 0, 1⟩
  | 3 => ⟨3, 2, 0, 2, 0, 1, 2, 0, 1, 0⟩
  | 4 => ⟨4, 2, 0, 3, 0, 2, 3, 0, 2, 0⟩
  | 5 => ⟨4, 3, 0, 3, 0, 3, 3, 0, 3, 0⟩
  | 6 => ⟨5, 2, 0, 3, 0, 0, 4, 0, 0, 0⟩
  | 7 => ⟨6, 1, 0, 6, 0, 4, 2, 0, 0, 0⟩
  | 8 => ⟨6, 1, 0, 6, 0, 4, 0, 1, 0, 0⟩
  | 9 => ⟨6, 1, 0, 6, 0, 4, 1, 0, 0, 0⟩
  | 10 => ⟨7, 2, 0, 7, 0, 5, 7, 0, 5, 0⟩
  | 11 => ⟨7, 2, 0, 8, 0, 5, 8, 0, 5, 0⟩
  | 12 => ⟨7, 2, 0, 9, 0, 5, 9, 0, 5, 0⟩
  | 13 => ⟨8, 2, 0, 10, 0, 2, 10, 0, 2, 0⟩
  | 14 => ⟨9, 2, 0, 10, 0, 0, 13, 0, 0, 0⟩
  | 15 => ⟨10, 2, 0, 14, 0, 0, 11, 0, 0, 0⟩
  | 16 => ⟨10, 2, 0, 14, 0, 0, 12, 0, 0, 0⟩
  | 17 => ⟨11, 3, 0, 15, 0, 3, 15, 0, 3, 0⟩
  | 18 => ⟨11, 3, 0, 16, 0, 3, 16, 0, 3, 0⟩
  | 19 => ⟨12, 4, 0, 17, 0, 6, 17, 0, 6, 2⟩
  | 20 => ⟨12, 4, 0, 18, 0, 6, 18, 0, 6, 2⟩
  | 21 => ⟨13, 4, 0, 20, 0, 2, 20, 0, 2, 0⟩
  | 22 => ⟨14, 4, 0, 20, 0, 0, 21, 0, 0, 0⟩
  | 23 => ⟨15, 4, 0, 22, 0, 0, 19, 0, 0, 0⟩
  | 24 => ⟨16, 3, 0, 23, 0, 3, 23, 0, 3, 0⟩
  | 25 => ⟨17, 3, 1, 24, 2, 6, 5, 3, 6, 0⟩
  | _ => ⟨18, 1, 0, 25, 0, 6, 0, 1, 0, 0⟩
theorem tbl_bounds (kd : ℕ) : (tbl kd).stg ≤ 19 ∧ (tbl kd).k0 ≤ 31 ∧ (tbl kd).k1 ≤ 31 := by
  unfold tbl; split <;> simp
theorem tbl_cm (p : Prm) (kd t b x' : ℕ) (h2 : 2 ≤ kd) (h26 : kd ≤ 26) :
    (Prm.isComp t kd && p.validB kd b x') =
      ((t == (tbl kd).stg) && vB (tbl kd).vc x' p.P p.Q p.W) := by
  interval_cases kd <;> simp [Prm.isComp, stg, Prm.validB, tbl, vB]
theorem tbl_src (p : Prm) (j t kd G a b x' k : ℕ) (h2 : 2 ≤ kd) (h26 : kd ≤ 26) :
    (p.compGate j t kd G a b x').src k =
      p.enc G (chK (tbl kd) (brB (tbl kd).br k p.g)) a
        (bV (chB (tbl kd) (brB (tbl kd).br k p.g)) b k p.g)
        (xV (chX (tbl kd) (brB (tbl kd).br k p.g)) x' k p.Q) := by
  interval_cases kd <;> by_cases hk : k = 0 <;>
    simp [Prm.compGate, tbl, chK, chB, chX, brB, bV, xV, andG, xorG, orG, norG, orSumG, laneG,
      exactG, hk, p.g_pos] <;> (by_cases hkg : k < p.g <;> simp [hkg, hk])
theorem tbl_sel (p : Prm) (j t kd G a b x' k : ℕ) (h2 : 2 ≤ kd) (h26 : kd ≤ 26) :
    selCode ((p.compGate j t kd G a b x').sel k) = scC (tbl kd).sc ∧
      selLane ((p.compGate j t kd G a b x').sel k) = scL (tbl kd).sc x' := by
  interval_cases kd <;>
    simp [Prm.compGate, tbl, andG, xorG, orG, norG, orSumG, laneG, exactG, selCode, selLane, scC,
      scL]
theorem tbl_hbc (kd k g : ℕ) (h : 3 ≤ chB (tbl kd) (brB (tbl kd).br k g)) : g ≤ k := by
  by_contra hc
  have hc' : ¬ k < g → False := fun h' => hc (by omega)
  unfold tbl at h
  split at h <;> simp only [chB, brB] at h <;> split_ifs at h <;> first | omega | simp_all
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def chainF (f : ℕ → Prog) : ℕ → ℕ → Prog
  | _, 0 => opsP dfltOut
  | m, n + 1 => .seq (opsP [.eqz 43 54]) (.ite 43 (f m) (.seq (opsP [.dec 54]) (chainF f (m + 1) n)))
theorem chainF_fw (f : ℕ → Prog) (kd : ℕ) (R : St → Prop) (Cc : ℕ) {st : St}
    (hcase : ∀ s, Frm CmW st s → Fw x W S (f kd) s R Cc) :
    ∀ n m s, Frm CmW st s → s.w 54 + m = kd → kd < m + n → s.w 54 < 2 ^ W →
      Fw x W S (chainF f m n) s R (n * (2 * opCost W S + ctlCost) + Cc) := by
  intro n
  induction n with
  | zero => intro m s _ h1 h2 _; omega
  | succ n ih =>
    intro m s hf h1 h2 h3
    refine fw_mono (c := opCost W S + ((opCost W S + (n * (2 * opCost W S + ctlCost) + Cc))
      + ctlCost)) ?_ (fun s h => h) (by rw [add_mul, one_mul]; omega)
    simp only [chainF]
    refine fw_seq (fw_mono (c' := opCost W S) (fw_ops [.eqz 43 54] rfl (by simp) s)
      (fun s h => h) (by simp)) ?_
    rintro _ rfl
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.eqz 43 54] s := ⟨_, rfl⟩
    rw [← hs1]
    have f1 : Frm CmW st s1 := hf.trans (by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, CmW]) s)
    have v : s1.w 43 % 2 = 1 ↔ s.w 54 = 0 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact ite01_mod _
    have e54 : s1.w 54 = s.w 54 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    refine fw_ite ?_ ?_
    · intro h
      have h0 := v.mp h
      have : m = kd := by omega
      subst this
      exact fw_mono (hcase s1 f1) (fun s h => h) (by omega)
    · intro h
      have h0 : s.w 54 ≠ 0 := fun h' => by have := v.mpr h'; omega
      refine fw_seq (fw_mono (c' := opCost W S) (fw_ops [.dec 54] rfl (by simp) s1)
        (fun s h => h) (by simp)) ?_
      rintro _ rfl
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W [.dec 54] s1 := ⟨_, rfl⟩
      rw [← hs2]
      have f2 : Frm CmW st s2 := f1.trans (by rw [hs2]; exact frm_ops _ _ (by simp [OkOp, CmW]) s1)
      have e : s2.w 54 = s.w 54 - 1 := by
        rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [e54, dec_mod (by omega) h3]
      exact ih (m + 1) s2 f2 (by omega) (by omega) (by omega)
def caseP (kd : ℕ) : Prog :=
  if kd = 0 then case0 else if kd = 1 then case1 else if kd ≤ 26 then simpleCase (tbl kd)
  else opsP dfltOut
def chainP : Prog := chainF caseP 0 32
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA CS494S.Sort CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
structure EC (p : Prm) (W : ℕ) (s : St) : Prop where
  ok : p.Ok
  hW : p.W = W
  w5 : s.w 5 = p.W
  w7 : s.w 7 = p.K
  w8 : s.w 8 = p.c0
  w9 : s.w 9 = p.lq
  w10 : s.w 10 = p.lx
  w11 : s.w 11 = p.g
  w12 : s.w 12 = p.Q
  w13 : s.w 13 = p.X
  w16 : s.w 16 = p.depth
  w34 : s.w 34 = p.P
  szW : p.sz < 2 ^ W
  lsW : p.LS < W
  dW : 64 * (p.depth + 1) < 2 ^ W
  cx : Cx W s
theorem EC.frm {p : Prm} {D : Wd → Prop} (hD : ∀ i, D i → 40 ≤ i.val) {s s' : St}
    (h : EC p W s) (f : Frm D s s') : EC p W s' := by
  have e : ∀ i : Wd, i.val < 40 → s'.w i = s.w i := fun i hi =>
    f.w i (fun hd => by have := hD i hd; omega)
  exact ⟨h.ok, h.hW, (e 5 (by decide)).trans h.w5, (e 7 (by decide)).trans h.w7,
    (e 8 (by decide)).trans h.w8, (e 9 (by decide)).trans h.w9, (e 10 (by decide)).trans h.w10,
    (e 11 (by decide)).trans h.w11, (e 12 (by decide)).trans h.w12,
    (e 13 (by decide)).trans h.w13, (e 16 (by decide)).trans h.w16,
    (e 34 (by decide)).trans h.w34, h.szW, h.lsW, h.dW,
    h.cx.frm (fun hd => by have := hD 20 hd; simp at this) f⟩
theorem EC.num {p : Prm} {s : St} (h : EC p W s) :
    6 ≤ W ∧ 4 ≤ p.c0 ∧ p.c0 < W ∧ p.lq < W ∧ p.lx < W ∧ p.lN + 1 < W ∧ p.c0 ≤ p.lN ∧
      p.g < 2 ^ W ∧ p.X < 2 ^ W ∧ p.P ≤ p.X := by
  have hok := h.ok
  have hL := h.lsW
  have he := p.eMax_ge
  have hm := hok.eMax_le
  unfold Prm.LS at hL
  rw [h.hW] at hm
  refine ⟨by omega, hok.c0_ge, by omega, by omega, by omega, by omega, hok.c0_le,
    two_pow_lt (by omega), two_pow_lt (by omega), hok.P_le⟩
structure CF (p : Prm) (W : ℕ) (j t i k : ℕ) (s : St) : Prop where
  ec : EC p W s
  w41 : s.w 41 = i
  w42 : s.w 42 = k
  w46 : s.w 46 = j
  w47 : s.w 47 = t
  w53 : s.w 53 = p.GOf i
  w55 : s.w 55 = p.aOf i
  w56 : s.w 56 = p.bOf i
  w57 : s.w 57 = p.xOf i
  hi : i < p.sz
  hk : k < (p.gate (19 * j + t) i).fanin
  hkW : k < 2 ^ W
  t1 : 1 ≤ t
  t19 : t ≤ 19
  hj : j < 4 ^ p.K
theorem gate_round (p : Prm) (j t i : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ 19) (hj : j < 4 ^ p.K) :
    p.gate (19 * j + t) i =
      if (Prm.isComp t (p.kOf i) && p.validB (p.kOf i) (p.bOf i) (p.xOf i)) then
        p.compGate j t (p.kOf i) (p.GOf i) (p.aOf i) (p.bOf i) (p.xOf i) else copyG i := by
  unfold Prm.gate
  rw [if_neg (by omega), if_pos (by omega)]
  have e1 : (19 * j + t - 1) / 19 = j := by omega
  have e2 : (19 * j + t - 1) % 19 + 1 = t := by omega
  rw [e1, e2]
theorem encV_eq (p : Prm) (G kc a b x' : ℕ) :
    encV G kc a b x' (2 ^ p.c0) (2 ^ p.lx) = p.enc G kc a b x' := rfl
theorem kaV_eq (p : Prm) (j G a x' : ℕ) :
    kaV p.K p.c0 p.lx j G a x' = p.kpos (Net.wire p.c0 p.K j (G * p.g + a)) x' := rfl
theorem CF.lev {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) :
    19 * j + t ≤ p.depth := by
  have := cf.hj; have := cf.t19; unfold Prm.depth; omega
theorem CF.src_lt {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) :
    (p.gate (19 * j + t) i).src k < 2 ^ W :=
  lt_trans ((p.node_ok cf.ec.ok _ i cf.lev cf.hi).1.2.2 k cf.hk).1 cf.ec.szW
def CPost (p : Prm) (j t i k : ℕ) (s s' : St) : Prop :=
  s'.w 43 = (p.gate (19 * j + t) i).src k ∧
  s'.w 44 = selCode ((p.gate (19 * j + t) i).sel k) ∧
  s'.w 45 = selLane ((p.gate (19 * j + t) i).sel k) ∧ Frm Sc s s'
def CCost (K W S : ℕ) : ℕ := KC K W S + 200 * U W S
theorem stg_big (kd : ℕ) (h1 : 27 ≤ kd) (h2 : kd < 32) : stg kd = 0 := by
  interval_cases kd <;> rfl
theorem case_big {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) (h27 : 27 ≤ p.kOf i) :
    Fw x W S (caseP (p.kOf i)) s (CPost p j t i k s) (CCost p.K W S) := by
  have hc : Prm.isComp t (p.kOf i) = false := by
    have := stg_big _ h27 (p.kOf_lt i)
    have := cf.t1
    simp only [Prm.isComp, this]; simp; omega
  have hg : p.gate (19 * j + t) i = copyG i := by
    rw [gate_round p j t i cf.t1 cf.t19 cf.hj, hc]; rfl
  unfold caseP
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine fw_mono dflt_fw ?_ (by unfold CCost KC; simp only [U]; omega)
  rintro s' ⟨c43, c44, c45, f⟩
  refine ⟨?_, ?_, ?_, f⟩ <;> rw [hg] <;> simp [copyG, selCode, selLane, c43, c44, c45, cf.w41]
theorem case_simple {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s)
    (h2 : 2 ≤ p.kOf i) (h26 : p.kOf i ≤ 26) :
    Fw x W S (caseP (p.kOf i)) s (CPost p j t i k s) (CCost p.K W S) := by
  obtain ⟨hW6, h4, hc0, hlq, hlx, hlN, hcl, hgW, hXW, hPX⟩ := cf.ec.num
  set kd := p.kOf i with hkd
  obtain ⟨hd, hk0, hk1⟩ := tbl_bounds kd
  have ec := cf.ec
  have hsrc := cf.src_lt
  have hgr := gate_round p j t i cf.t1 cf.t19 cf.hj
  rw [← hkd] at hgr
  have hcm := tbl_cm p kd t (p.bOf i) (p.xOf i) h2 h26
  have hs := simpleCase_fw (x := x) (S := S) (tbl kd) (st := s) hd hk0 hk1
    (by rw [cf.w47]; exact const_lt t hW6 (by have := cf.t19; omega))
    (by rw [ec.w9]; exact hlq) (by rw [ec.w12, ec.w9]; rfl) hW6
    (by rw [cf.w57]; exact lt_trans (p.xOf_lt i) hXW) (by rw [cf.w42]; exact cf.hkW)
    (by rw [ec.w11]; exact hgW) (by rw [ec.w8]; omega) (by rw [ec.w10]; omega)
    (by rw [ec.w11, ec.w8]; rfl)
    (by rw [cf.w42, ec.w11]; exact tbl_hbc kd k p.g)
    (by
      intro hc
      rw [cf.w47, cf.w57, ec.w34, ec.w12, ec.w5, ← hcm] at hc
      rw [hgr, if_pos hc, tbl_src p j t kd _ _ _ _ k h2 h26] at hsrc
      rw [cf.w53, cf.w42, ec.w11, cf.w55, cf.w56, cf.w57, ec.w12, ec.w8, ec.w10, encV_eq]
      exact hsrc)
    ec.cx
  unfold caseP
  rw [if_neg (by omega), if_neg (by omega), if_pos h26]
  refine fw_mono hs ?_ (by unfold CCost; simp only [U]; omega)
  rintro s' ⟨c43, c44, c45, f⟩
  rw [cf.w47, cf.w57, ec.w34, ec.w12, ec.w5, ← hcm, cf.w53, cf.w42, ec.w11, cf.w55, cf.w56,
    ec.w8, ec.w10, cf.w41, encV_eq] at c43
  rw [cf.w47, cf.w57, ec.w34, ec.w12, ec.w5, ← hcm] at c44 c45
  refine ⟨?_, ?_, ?_, f⟩ <;> rw [hgr]
  · by_cases hc : (Prm.isComp t kd && p.validB kd (p.bOf i) (p.xOf i)) = true
    · rw [if_pos hc] at c43 ⊢; rw [c43, tbl_src p j t kd _ _ _ _ k h2 h26]
    · rw [if_neg hc] at c43 ⊢; rw [c43]; rfl
  · by_cases hc : (Prm.isComp t kd && p.validB kd (p.bOf i) (p.xOf i)) = true
    · rw [if_pos hc] at c44 ⊢; rw [c44, (tbl_sel p j t kd _ _ _ _ k h2 h26).1]
    · rw [if_neg hc] at c44 ⊢; rw [c44]; rfl
  · by_cases hc : (Prm.isComp t kd && p.validB kd (p.bOf i) (p.xOf i)) = true
    · rw [if_pos hc] at c45 ⊢; rw [c45, (tbl_sel p j t kd _ _ _ _ k h2 h26).2]
    · rw [if_neg hc] at c45 ⊢; rw [c45]; rfl
theorem sel_k01 (p : Prm) (j t kd G a b x' k : ℕ) (h : kd ≤ 1) :
    (p.compGate j t kd G a b x').sel k = .al := by
  interval_cases kd <;> simp only [Prm.compGate] <;> (try split_ifs) <;> rfl
theorem sel_al {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) (h : p.kOf i ≤ 1) :
    (p.gate (19 * j + t) i).sel k = .al := by
  rw [gate_round p j t i cf.t1 cf.t19 cf.hj]
  split_ifs
  · exact sel_k01 p j t _ _ _ _ _ k h
  · rfl
theorem case_zero {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) (h0 : p.kOf i = 0) :
    Fw x W S (caseP (p.kOf i)) s (CPost p j t i k s) (CCost p.K W S) := by
  obtain ⟨hW6, h4, hc0, hlq, hlx, hlN, hcl, hgW, hXW, hPX⟩ := cf.ec.num
  have ec := cf.ec
  have hsel := sel_al cf (by omega)
  have hgr := gate_round p j t i cf.t1 cf.t19 cf.hj
  rw [h0] at hgr
  have hsrc := cf.src_lt
  have hpos : p.GOf i * p.g + p.aOf i < p.N := p.pos_lt _ _ hcl (p.GOf_lt i cf.hi) (p.aOf_lt i)
  have hs := case0_fw (x := x) (S := S) p.K (st := s) hW6 (by rw [ec.w8]; exact h4)
    (by rw [ec.w8]; omega) (by rw [ec.w10]; omega) (by rw [ec.w11, ec.w8]; rfl)
    (by rw [cf.w46]; exact cf.hj)
    (by rw [cf.w53, ec.w8, cf.w55]; exact hpos) (by rw [ec.w8]; exact hlN)
    (by
      rw [ec.w8, ec.w10, cf.w57]; intro r hr
      exact lt_trans (p.kpos_lt r _ hcl hr (p.xOf_lt i)) ec.szW)
    (by
      rw [cf.w56, cf.w57, ec.w34, cf.w47, cf.w53, cf.w42, cf.w55, ec.w8, ec.w10, encV_eq]
      intro hb hx ht
      subst ht
      rw [hgr, if_pos (by simp [Prm.isComp, stg, Prm.validB, hb, hx])] at hsrc
      simpa [Prm.compGate, xorG] using hsrc)
    (by rw [cf.w47]; exact const_lt t hW6 (by have := cf.t19; omega)) ec.cx
  unfold caseP
  rw [if_pos h0]
  refine fw_mono hs ?_ (by unfold CCost; omega)
  rintro s' ⟨c43, c44, c45, f⟩
  rw [cf.w56, cf.w57, ec.w34, cf.w47, ec.w8, ec.w10, cf.w46, cf.w53, cf.w55, cf.w42, cf.w41,
    kaV_eq, encV_eq] at c43
  refine ⟨?_, by rw [hsel, c44]; rfl, by rw [hsel, c45]; rfl, f⟩
  rw [hgr, c43]
  by_cases hb : p.bOf i = 0 ∧ p.xOf i < p.P
  · rw [if_pos hb]
    by_cases ht1 : t = 1
    · subst ht1
      rw [if_pos rfl, if_pos (by simp [Prm.isComp, stg, Prm.validB, hb.1, hb.2])]
      simp [Prm.compGate, copyG]
    · rw [if_neg ht1]
      by_cases ht19 : t = 19
      · subst ht19
        rw [if_pos rfl, if_pos (by simp [Prm.isComp, stg, Prm.validB, hb.1, hb.2])]
        simp [Prm.compGate, xorG]
      · rw [if_neg ht19, if_neg (by simp [Prm.isComp, stg, ht1, ht19])]; rfl
  · rw [if_neg hb, if_neg (by
      simp only [Prm.validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; tauto)]
    rfl
theorem case_one {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) (h1 : p.kOf i = 1) :
    Fw x W S (caseP (p.kOf i)) s (CPost p j t i k s) (CCost p.K W S) := by
  obtain ⟨hW6, h4, hc0, hlq, hlx, hlN, hcl, hgW, hXW, hPX⟩ := cf.ec.num
  have ec := cf.ec
  have hsel := sel_al cf (by omega)
  have hgr := gate_round p j t i cf.t1 cf.t19 cf.hj
  rw [h1] at hgr
  have hposA : p.GOf i * p.g + p.aOf i < p.N := p.pos_lt _ _ hcl (p.GOf_lt i cf.hi) (p.aOf_lt i)
  have hposB : p.GOf i * p.g + p.bOf i < p.N := p.pos_lt _ _ hcl (p.GOf_lt i cf.hi) (p.bOf_lt i)
  have hs := case1_fw (x := x) (S := S) p.K (st := s) hW6 (by rw [ec.w8]; exact h4)
    (by rw [ec.w8]; omega) (by rw [ec.w10]; omega) (by rw [ec.w11, ec.w8]; rfl)
    (by rw [cf.w46]; exact cf.hj)
    (by rw [cf.w53, ec.w8, cf.w55]; exact hposA) (by rw [cf.w53, ec.w8, cf.w56]; exact hposB)
    (by rw [ec.w8]; exact hlN)
    (by
      rw [ec.w8, ec.w10, cf.w57]; intro r hr
      exact lt_trans (p.kpos_lt r _ hcl hr (p.xOf_lt i)) ec.szW)
    (by rw [cf.w47]; exact const_lt t hW6 (by have := cf.t19; omega)) ec.cx
  unfold caseP
  rw [if_neg (by omega), if_pos h1]
  refine fw_mono hs ?_ (by unfold CCost; omega)
  rintro s' ⟨c43, c44, c45, f⟩
  rw [cf.w57, ec.w34, cf.w47, ec.w8, ec.w10, cf.w46, cf.w53, cf.w55, cf.w56, cf.w42, cf.w41,
    kaV_eq] at c43
  refine ⟨?_, by rw [hsel, c44]; rfl, by rw [hsel, c45]; rfl, f⟩
  rw [hgr, c43]
  by_cases hx : p.xOf i < p.P
  · rw [if_pos hx]
    by_cases ht1 : t = 1
    · subst ht1
      rw [if_pos rfl, if_pos (show (Prm.isComp 1 1 && p.validB 1 (p.bOf i) (p.xOf i)) = true by
        simp [Prm.isComp, stg, Prm.validB, hx])]
      simp only [Prm.compGate, xorG]
      split_ifs <;> rfl
    · rw [if_neg ht1, if_neg (by simp [Prm.isComp, stg, ht1])]; rfl
  · rw [if_neg hx, if_neg (by simp [Prm.validB, hx])]
    rfl
theorem caseP_ok {p : Prm} {j t i k : ℕ} {s : St} (cf : CF p W j t i k s) :
    Fw x W S (caseP (p.kOf i)) s (CPost p j t i k s) (CCost p.K W S) := by
  rcases Nat.lt_or_ge (p.kOf i) 2 with h | h
  · rcases Nat.lt_or_ge (p.kOf i) 1 with h' | h'
    · exact case_zero cf (by omega)
    · exact case_one cf (by omega)
  · rcases Nat.lt_or_ge (p.kOf i) 27 with h' | h'
    · exact case_simple cf h (by omega)
    · exact case_big cf h'
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def tailL : List Op := [.copy 50 51, .copy 43 11, .dec 43, .band 50 50 43, .zero 49, .zero 51,
  .copy 52 57, .zero 44, .zero 45]
def rtProg : Prog :=
  .seq (shL 51 53 8) (.seq (opsP [.add 51 51 55, .copy 50 7]) (.seq foutProg (.seq (shR 48 51 8)
    (opsP tailL))))
theorem sc_foW : ∀ i, FoW i → Sc i := by
  intro i h; simp only [FoW, Jk, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
theorem rtProg_fw {st : St} (h8 : 4 ≤ st.w 8) (h11 : st.w 11 = 2 ^ st.w 8)
    (hpos : st.w 53 * 2 ^ st.w 8 + st.w 55 < 2 ^ Net.cs (st.w 8) (st.w 7))
    (hKW : Net.cs (st.w 8) (st.w 7) + 1 < W) (hC : Cx W st) :
    Fw x W S rtProg st (fun s =>
      s.w 48 = Net.fout (st.w 8) (st.w 7) (st.w 53 * 2 ^ st.w 8 + st.w 55) / 2 ^ st.w 8 ∧
      s.w 49 = 0 ∧
      s.w 50 = Net.fout (st.w 8) (st.w 7) (st.w 53 * 2 ^ st.w 8 + st.w 55) % 2 ^ st.w 8 ∧
      s.w 51 = 0 ∧ s.w 52 = st.w 57 ∧ s.w 44 = 0 ∧ s.w 45 = 0 ∧ Frm Sc st s)
      ((st.w 7 + 2) * (st.w 7 + 2) * (70 * U W S) + 50 * opCost W S) := by
  set K := st.w 7 with hK
  set r := Net.fout (st.w 8) K (st.w 53 * 2 ^ st.w 8 + st.w 55) with hr
  have hc0K : st.w 8 ≤ Net.cs (st.w 8) K := Net.cs_ge (st.w 8) K
  have hKpow : 2 ^ Net.cs (st.w 8) K < 2 ^ W := two_pow_lt (by omega)
  have hrlt : r < 2 ^ Net.cs (st.w 8) K := Net.fout_lt (st.w 8) K _ h8 hpos
  refine fw_mono (c := 16 * opCost W S + (2 * opCost W S + ((K + 2) * (K + 2) * (70 * U W S) +
    (16 * opCost W S + 9 * opCost W S)))) ?_ (fun s h => h) (by omega)
  unfold rtProg
  refine fw_seq (shL_c 51 53 8 (by simp [Jk]) (by omega) (by omega) hC) ?_
  rintro s1 ⟨a51, h1⟩
  have f1 : Frm Sc st s1 := h1.mono (fun i hi => by
    rcases hi with h | h
    · subst h; simp [Sc]
    · exact sc_jk i h)
  refine fw_seq (fw_ops [.add 51 51 55, .copy 50 7] rfl (by simp) s1) ?_
  rintro _ rfl
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W [.add 51 51 55, .copy 50 7] s1 := ⟨_, rfl⟩
  rw [← hs2]
  have b51 : s2.w 51 = st.w 53 * 2 ^ (st.w 8) + st.w 55 := by
    rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [a51, h1.w 55 (by simp [Jk]), Nat.mod_eq_of_lt (by omega)]
  have b50 : s2.w 50 = K := by rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h1.w 7 (by simp [Jk])
  have q2 : ∀ i : Wd, ¬ Jk i → i ≠ 50 → i ≠ 51 → s2.w i = st.w i := by
    intro i h0 h5 h6; rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [h5, h6]; exact h1.w i (by simp [h0, h6])
  have f2 : Frm Sc st s2 := f1.trans (by rw [hs2]; exact frm_ops _ _ (by simp [OkOp, Sc]) s1)
  have C2 : Cx W s2 := hC.frm (by simp [Sc]) f2
  have p8 : s2.w 8 = st.w 8 := q2 8 (by simp [Jk]) (by decide) (by decide)
  have hw := foutProg_fw (x := x) (S := S) (st := s2) (by rw [p8]; exact h8)
    (by rw [p8, b50]; exact hKW) (by rw [p8, b50, b51]; exact hpos) C2
  rw [p8, b50, b51] at hw
  refine fw_seq hw ?_
  rintro s3 ⟨c51, h3⟩
  have p57 : s3.w 57 = st.w 57 := by
    rw [h3.w 57 (by simp [FoW, Jk]), q2 57 (by simp [Jk]) (by decide) (by decide)]
  have p8' : s3.w 8 = st.w 8 := by rw [h3.w 8 (by simp [FoW, Jk]), p8]
  have p11 : s3.w 11 = 2 ^ st.w 8 := by
    rw [h3.w 11 (by simp [FoW, Jk]), q2 11 (by simp [Jk]) (by decide) (by decide), h11]
  have C3 : Cx W s3 := C2.frm (by simp [FoW, Jk]) h3
  refine fw_seq (shR_c 48 51 8 (by simp [Jk]) (by rw [c51]; omega) (by rw [p8']; omega) C3) ?_
  rintro s4 ⟨d48, h4⟩
  rw [c51, p8'] at d48
  have d51 : s4.w 51 = r := by rw [h4.w 51 (by simp [Jk]), c51]
  have d57 : s4.w 57 = st.w 57 := by rw [h4.w 57 (by simp [Jk]), p57]
  have d11 : s4.w 11 = 2 ^ st.w 8 := by rw [h4.w 11 (by simp [Jk]), p11]
  refine fw_mono (fw_ops tailL rfl (by simp [tailL]) s4) ?_ (by simp [tailL])
  rintro _ rfl
  refine ⟨by unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d48, by unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), ?_, by unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])),
    by unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d57, by unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), by unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])), ?_⟩
  · unfold tailL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [d51, d11, mask_eq _ _ W (by omega)]
  · refine f2.trans ((h3.mono sc_foW).trans ((h4.mono (fun i hi => by
      rcases hi with h | h
      · subst h; simp [Sc]
      · exact sc_jk i h)).trans (frm_ops _ _ (by simp [tailL, OkOp, Sc]) s4)))
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA CS494S.Sort CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ} {k : ℕ}
def roundP : Prog := .seq divProg (.seq fldProg chainP)
theorem divW_ge : ∀ i, DivW i → 40 ≤ i.val := by
  intro i h; simp only [DivW, Fin.ext_iff] at h; simp at h; omega
theorem flW_ge : ∀ i, FlW i → 40 ≤ i.val := by
  intro i h; simp only [FlW, Jk, Fin.ext_iff] at h; simp at h; omega
theorem cmW_ge : ∀ i, CmW i → 40 ≤ i.val := by
  intro i h; simp only [CmW, Fin.ext_iff] at h; simp at h; omega
theorem sc_divW : ∀ i, DivW i → Sc i := by
  intro i h; simp only [DivW, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
theorem sc_flW : ∀ i, FlW i → Sc i := by
  intro i h; simp only [FlW, Jk, Sc, Fin.ext_iff] at h ⊢; simp at h; omega
def BPost (p : Prm) (ℓ i k : ℕ) (s s' : St) : Prop :=
  s'.w 43 = (p.gate ℓ i).src k ∧ s'.w 44 = selCode ((p.gate ℓ i).sel k) ∧
  s'.w 45 = selLane ((p.gate ℓ i).sel k) ∧ Frm Sc s s'
theorem roundP_fw {p : Prm} {s : St} (ec : EC p W s) (hl1 : 1 ≤ s.w 40)
    (hl : s.w 40 ≤ 19 * 4 ^ p.K) (hi : s.w 41 < p.sz)
    (hk : s.w 42 < (p.gate (s.w 40) (s.w 41)).fanin) (hkW : s.w 42 < 2 ^ W) :
    Fw x W S roundP s (BPost p (s.w 40) (s.w 41) (s.w 42) s)
      (1000 * (Nat.log 2 (s.w 40) + 2) * (opCost W S + ctlCost) +
        (100 * opCost W S + (32 * (2 * opCost W S + ctlCost) + CCost p.K W S))) := by
  obtain ⟨hW6, h4, hc0, hlq, hlx, hlN, hcl, hgW, hXW, hPX⟩ := ec.num
  have hdW := ec.dW
  have hdep : p.depth = 19 * 4 ^ p.K + 1 := rfl
  have hiW : s.w 41 < 2 ^ W := lt_trans hi ec.szW
  unfold roundP
  refine fw_seq (divProg_fw hl1 (by omega)) ?_
  rintro s1 ⟨a46, a47, f1⟩
  have ec1 : EC p W s1 := ec.frm divW_ge f1
  have e1 : ∀ i : Wd, i.val < 46 → s1.w i = s.w i := fun i hi =>
    f1.w i (fun h => by have := divW_ge i h; simp only [DivW, Fin.ext_iff] at h; simp at h; omega)
  have hfl := fldProg_fw (x := x) (S := S) (st := s1) hW6 (by rw [ec1.w13, ec1.w10]; rfl)
    (by rw [ec1.w11, ec1.w8]; rfl) (by rw [ec1.w10]; omega) (by rw [ec1.w8]; omega)
    (by rw [e1 41 (by decide)]; exact hiW) ec1.cx
  rw [e1 41 (by decide), ec1.w13, ec1.w11] at hfl
  refine fw_seq hfl ?_
  rintro s2 ⟨b57, b56, b55, b54, b53, f2⟩
  have ec2 : EC p W s2 := ec1.frm flW_ge f2
  have e2 : ∀ i : Wd, i.val < 48 → s2.w i = s1.w i := fun i hi =>
    f2.w i (fun h => by simp only [FlW, Jk, Fin.ext_iff] at h; simp at h; omega)
  have hkd : p.kOf (s.w 41) < 32 := p.kOf_lt _
  set j := (s.w 40 - 1) / 19 with hj
  set t := (s.w 40 - 1) % 19 + 1 with ht
  have hℓ : 19 * j + t = s.w 40 := by omega
  have hcase : ∀ s', Frm CmW s2 s' → Fw x W S (caseP (p.kOf (s.w 41))) s'
      (BPost p (s.w 40) (s.w 41) (s.w 42) s) (CCost p.K W S) := by
    intro s' f'
    have g : ∀ i : Wd, i ≠ 43 → i ≠ 54 → s'.w i = s2.w i := fun i a b =>
      f'.w i (by simp only [CmW, not_or]; exact ⟨a, b⟩)
    have cf : CF p W j t (s.w 41) (s.w 42) s' :=
      { ec := ec2.frm cmW_ge f'
        w41 := by rw [g 41 (by decide) (by decide), e2 41 (by decide), e1 41 (by decide)]
        w42 := by rw [g 42 (by decide) (by decide), e2 42 (by decide), e1 42 (by decide)]
        w46 := by rw [g 46 (by decide) (by decide), e2 46 (by decide), a46]
        w47 := by rw [g 47 (by decide) (by decide), e2 47 (by decide), a47]
        w53 := by rw [g 53 (by decide) (by decide), b53]; rfl
        w55 := by rw [g 55 (by decide) (by decide), b55]; rfl
        w56 := by rw [g 56 (by decide) (by decide), b56]; rfl
        w57 := by rw [g 57 (by decide) (by decide), b57]; rfl
        hi := hi
        hk := by rw [hℓ]; exact hk
        hkW := hkW
        t1 := by omega
        t19 := by omega
        hj := by omega }
    refine fw_mono (caseP_ok cf) ?_ le_rfl
    rintro s'' ⟨c43, c44, c45, f''⟩
    rw [hℓ] at c43 c44 c45
    exact ⟨c43, c44, c45, (f1.mono sc_divW).trans ((f2.mono sc_flW).trans
      ((f'.mono sc_cmW).trans f''))⟩
  exact chainF_fw caseP _ _ _ hcase 32 0 s2 (Frm.refl _ _) (by rw [b54]; rfl) (by omega)
    (by rw [b54]; exact const_lt _ hW6 (by have := p.kOf_lt (s.w 41); unfold Prm.kOf at this; omega))
def rcmL : List Op := [.eqz 43 54, .eqz 44 56, .band 54 43 44, .lt 44 57 34, .band 54 54 44]
def routeP : Prog :=
  .seq fldProg (.seq (opsP rcmL) (.ite 54 (.seq rtProg encProg) (opsP dfltOut)))
theorem band3_mod (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
    ((((if A then 1 else 0 : ℕ) &&& (if B then 1 else 0)) &&& (if C then 1 else 0)) % 2 = 1) ↔
      (A ∧ B) ∧ C := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a, b, c]
theorem gate_depth (p : Prm) (i : ℕ) :
    p.gate p.depth i = if p.kOf i = 0 ∧ p.validB 0 (p.bOf i) (p.xOf i) = true then
      copyG (p.kpos (Net.fout p.c0 p.K (p.GOf i * p.g + p.aOf i)) (p.xOf i)) else copyG i := by
  unfold Prm.gate Prm.depth
  rw [if_neg (by omega), if_neg (by omega)]
theorem routeP_fw {p : Prm} {s : St} (ec : EC p W s) (hi : s.w 41 < p.sz) :
    Fw x W S routeP s (BPost p p.depth (s.w 41) k s)
      (100 * opCost W S + (5 * opCost W S + (((p.K + 2) * (p.K + 2) * (70 * U W S) +
        50 * opCost W S + 60 * opCost W S) + ctlCost))) := by
  obtain ⟨hW6, h4, hc0, hlq, hlx, hlN, hcl, hgW, hXW, hPX⟩ := ec.num
  have hiW : s.w 41 < 2 ^ W := lt_trans hi ec.szW
  have hsel : ∀ k', (p.gate p.depth (s.w 41)).sel k' = .al := by
    intro k'; rw [gate_depth]; split_ifs <;> rfl
  unfold routeP
  have hfl := fldProg_fw (x := x) (S := S) (st := s) hW6 (by rw [ec.w13, ec.w10]; rfl)
    (by rw [ec.w11, ec.w8]; rfl) (by rw [ec.w10]; omega) (by rw [ec.w8]; omega) hiW ec.cx
  rw [ec.w13, ec.w11] at hfl
  refine fw_seq hfl ?_
  rintro s1 ⟨b57, b56, b55, b54, b53, f1⟩
  have ec1 : EC p W s1 := ec.frm flW_ge f1
  have e1 : ∀ i : Wd, i.val < 48 → s1.w i = s.w i := fun i hi =>
    f1.w i (fun h => by simp only [FlW, Jk, Fin.ext_iff] at h; simp at h; omega)
  refine fw_seq (fw_ops rcmL rfl (by simp [rcmL]) s1) ?_
  rintro _ rfl
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W rcmL s1 := ⟨_, rfl⟩
  rw [← hs2]
  have q2 : ∀ i : Wd, i ≠ 43 → i ≠ 44 → i ≠ 54 → s2.w i = s1.w i := by
    intro i a b c; rw [hs2]; unfold rcmL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a, b, c]
  have v54 : s2.w 54 % 2 = 1 ↔ (p.kOf (s.w 41) = 0 ∧ p.bOf (s.w 41) = 0) ∧
      p.xOf (s.w 41) < p.P := by
    rw [hs2]; unfold rcmL; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    rw [b54, b56, b57, ec1.w34]; exact band3_mod _ _ _
  have f2 : Frm Sc s1 s2 := by rw [hs2]; exact frm_ops _ _ (by simp [rcmL, OkOp, Sc]) s1
  have ec2 : EC p W s2 := ec1.frm (fun i h => by simp only [Sc] at h; omega) f2
  have fS : Frm Sc s s2 := (f1.mono sc_flW).trans f2
  have hvl : (p.kOf (s.w 41) = 0 ∧ p.validB 0 (p.bOf (s.w 41)) (p.xOf (s.w 41)) = true) ↔
      (p.kOf (s.w 41) = 0 ∧ p.bOf (s.w 41) = 0) ∧ p.xOf (s.w 41) < p.P := by
    simp only [Prm.validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; tauto
  refine fw_ite ?_ ?_
  · intro hc
    have hcm := v54.mp hc
    have p41 : s2.w 41 = s.w 41 := by rw [q2 41 (by decide) (by decide) (by decide), e1 41 (by decide)]
    have r53 : s2.w 53 = p.GOf (s.w 41) := by
      rw [q2 53 (by decide) (by decide) (by decide), b53]; rfl
    have r55 : s2.w 55 = p.aOf (s.w 41) := by
      rw [q2 55 (by decide) (by decide) (by decide), b55]; rfl
    have r57 : s2.w 57 = p.xOf (s.w 41) := by
      rw [q2 57 (by decide) (by decide) (by decide), b57]; rfl
    have hpos : p.GOf (s.w 41) * p.g + p.aOf (s.w 41) < p.N :=
      p.pos_lt _ _ hcl (p.GOf_lt _ hi) (p.aOf_lt _)
    have hr := rtProg_fw (x := x) (S := S) (st := s2) (by rw [ec2.w8]; exact h4)
      (by rw [ec2.w11, ec2.w8]; rfl) (by rw [r53, ec2.w8, r55, ec2.w7]; exact hpos)
      (by rw [ec2.w8, ec2.w7]; exact hlN) ec2.cx
    rw [r53, ec2.w8, r55, ec2.w7, r57] at hr
    refine fw_seq hr ?_
    rintro s3 ⟨a48, a49, a50, a51, a52, a44, a45, f3⟩
    have ec3 : EC p W s3 := ec2.frm (fun i h => by simp only [Sc] at h; omega) f3
    have hrl := Net.fout_lt p.c0 p.K _ h4 hpos
    have he := encProg_fw (x := x) (S := S) (st := s3) (by rw [ec3.w8]; omega)
      (by rw [ec3.w10]; omega)
      (by rw [a48, a49, a50, a51, a52, ec3.w8, ec3.w10]
          exact lt_trans (p.kpos_lt _ _ hcl hrl (p.xOf_lt _)) ec.szW) ec3.cx
    refine fw_mono he ?_ le_rfl
    rintro s4 ⟨c43, f4⟩
    refine ⟨?_, ?_, ?_, fS.trans (f3.trans (f4.mono sc_enW))⟩
    · rw [c43, a48, a49, a50, a51, a52, ec3.w8, ec3.w10, gate_depth, if_pos (hvl.mpr hcm)]; rfl
    · rw [f4.w 44 (by simp [EnW, Jk]), a44, hsel]; rfl
    · rw [f4.w 45 (by simp [EnW, Jk]), a45, hsel]; rfl
  · intro hc
    have hcm : ¬ ((p.kOf (s.w 41) = 0 ∧ p.bOf (s.w 41) = 0) ∧ p.xOf (s.w 41) < p.P) :=
      fun h => by have := v54.mpr h; omega
    refine fw_mono dflt_fw ?_ (by simp only [U]; omega)
    rintro s4 ⟨c43, c44, c45, f4⟩
    refine ⟨?_, by rw [c44, hsel]; rfl, by rw [c45, hsel]; rfl, fS.trans f4⟩
    rw [c43, q2 41 (by decide) (by decide) (by decide), e1 41 (by decide), gate_depth,
      if_neg (fun h => hcm (hvl.mp h))]
    rfl
def zL : List Wd := [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
theorem mem_zL : ∀ d : Wd, d ∈ zL ↔ 46 ≤ d.val ∧ d.val < 64 := by decide
def finL : List Op := .setDA 59 :: zL.map Op.zero
def dEdgeProg : Prog :=
  .seq (opsP [.getDA 59, .lt 43 40 16]) (.seq (.ite 43 roundP routeP) (opsP finL))
theorem zeros_apply (l : List Wd) (s : St) :
    (applyAll x W (l.map Op.zero) s).w = (fun d => if d ∈ l then 0 else s.w d) ∧
    (applyAll x W (l.map Op.zero) s).da = s.da ∧
    (applyAll x W (l.map Op.zero) s).dirty = s.dirty ∧
    (applyAll x W (l.map Op.zero) s).stk = s.stk := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a l ih =>
    simp only [List.map_cons, applyAll_cons, Op.apply]
    obtain ⟨h1, h2, h3, h4⟩ := ih (s.set a 0)
    refine ⟨?_, h2, h3, h4⟩
    rw [h1]; funext d
    by_cases hd : d = a
    · subst hd; simp
    · simp [hd]
def TCost (K ℓ W S : ℕ) : ℕ := 1000 * (Nat.log 2 ℓ + 2) * U W S + KC K W S + 600 * U W S
theorem dEdgeProg_fw {p : Prm} {st : St} (ec : EC p W st) (h1 : 1 ≤ st.w 40)
    (hd : st.w 40 ≤ p.depth) (hi : st.w 41 < p.sz)
    (hk : st.w 42 < (p.gate (st.w 40) (st.w 41)).fanin) (hb : ∀ i, st.w i < 2 ^ W) :
    Fw x W S dEdgeProg st (fun s =>
      s.w 43 = (p.gate (st.w 40) (st.w 41)).src (st.w 42) ∧
      s.w 44 = selCode ((p.gate (st.w 40) (st.w 41)).sel (st.w 42)) ∧
      s.w 45 = selLane ((p.gate (st.w 40) (st.w 41)).sel (st.w 42)) ∧
      (∀ i : Wd, (i.val < 43 ∨ 64 ≤ i.val) → s.w i = st.w i) ∧
      s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧ ∀ i, s.w i < 2 ^ W)
      (TCost p.K (st.w 40) W S) := by
  obtain ⟨hW6, h4, hc0, hlq, hlx, hlN, hcl, hgW, hXW, hPX⟩ := ec.num
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hdep : p.depth = 19 * 4 ^ p.K + 1 := rfl
  set ℓ := st.w 40 with hℓ
  set i := st.w 41 with hi'
  set k := st.w 42 with hk'
  obtain ⟨hsrc, hselk⟩ := (p.node_ok ec.ok ℓ i hd hi).1.2.2 k hk
  have hKC : (p.K + 2) * (p.K + 2) * (70 * U W S) ≤ (p.K + 2) * (p.K + 2) * (101 * U W S) :=
    Nat.mul_le_mul_left _ (by omega)
  refine fw_mono (c := 2 * opCost W S + ((1000 * (Nat.log 2 ℓ + 2) * U W S + KC p.K W S +
    500 * U W S + ctlCost) + 19 * opCost W S)) ?_ (fun s h => h)
    (by unfold TCost; simp only [U]; omega)
  unfold dEdgeProg
  refine fw_seq (fw_ops [.getDA 59, .lt 43 40 16] rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.getDA 59, .lt 43 40 16] st := ⟨_, rfl⟩
  rw [← hs1]
  have q1 : ∀ i : Wd, i ≠ 43 → i ≠ 59 → s1.w i = st.w i := by
    intro i a b; rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [a, b]
  have a59 : s1.w 59 = st.da := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
  have a43 : s1.w 43 % 2 = 1 ↔ ℓ < p.depth := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [ec.w16]; exact ite01_mod _
  have f1 : Frm (fun i => i = 43 ∨ i = 59) st s1 := by
    rw [hs1]; exact frm_ops _ _ (by simp [OkOp]) st
  have ec1 : EC p W s1 := ec.frm (fun i h => by rcases h with rfl | rfl <;> decide) f1
  have e40 : s1.w 40 = ℓ := q1 40 (by decide) (by decide)
  have e41 : s1.w 41 = i := q1 41 (by decide) (by decide)
  have e42 : s1.w 42 = k := q1 42 (by decide) (by decide)
  refine fw_seq (Q1 := BPost p ℓ i k s1)
    (c1 := (1000 * (Nat.log 2 ℓ + 2) * U W S + KC p.K W S + 500 * U W S) + ctlCost)
    (fw_ite ?_ ?_) ?_
  · intro hc
    have hlt := a43.mp hc
    have hr := roundP_fw (x := x) (S := S) ec1 (by rw [e40]; exact h1) (by rw [e40]; omega)
      (by rw [e41]; exact hi) (by rw [e40, e41, e42]; exact hk) (by rw [e42]; exact hb 42)
    rw [e40, e41, e42] at hr
    refine fw_mono hr (fun s h => h) ?_
    unfold CCost; simp only [U]; omega
  · intro hc
    have hge : ¬ ℓ < p.depth := fun h => by have := a43.mpr h; omega
    have heq : ℓ = p.depth := by omega
    have hr := routeP_fw (x := x) (S := S) (k := k) ec1 (by rw [e41]; exact hi)
    rw [e41] at hr
    refine fw_mono hr (fun s h => by rw [heq]; exact h) ?_
    unfold KC; simp only [U] at hKC ⊢; omega
  · rintro s2 ⟨c43, c44, c45, f2⟩
    refine fw_mono (fw_ops finL rfl (by simp [finL, zL]) s2) ?_ (by simp [finL, zL])
    rintro _ rfl
    obtain ⟨zw, zda, zdi, zst⟩ := zeros_apply (x := x) (W := W) zL (Op.apply x W s2 (.setDA 59))
    simp only [finL, applyAll_cons]
    rw [zw, zda, zdi, zst]
    beta_reduce
    have nz : ∀ d : Wd, (d.val < 46 ∨ 64 ≤ d.val) → (if d ∈ zL then 0 else
        (Op.apply x W s2 (.setDA 59)).w d) = s2.w d := by
      intro d hd; rw [if_neg (by rw [mem_zL]; omega)]; rfl
    have nsc : ∀ d : Wd, (d.val < 43 ∨ 64 ≤ d.val) → s2.w d = st.w d := by
      intro d hd
      rw [f2.w d (by simp only [Sc]; omega), q1 d (fun h => by subst h; simp at hd)
        (fun h => by subst h; simp at hd)]
    refine ⟨by rw [nz 43 (by decide), c43], by rw [nz 44 (by decide), c44],
      by rw [nz 45 (by decide), c45], fun d hd => by rw [nz d (by omega), nsc d hd], ?_,
      by simp only [Op.apply]; rw [f2.2.1, f1.2.1], by simp only [Op.apply]; rw [f2.2.2.2, f1.2.2.2],
      ?_⟩
    · simp only [Op.apply]; rw [f2.w 59 (by simp [Sc]), a59]
    · intro d
      by_cases hz : d ∈ zL
      · rw [if_pos hz]; exact Nat.two_pow_pos W
      · rw [if_neg hz]
        have hd := (mem_zL d).not.mp hz
        show s2.w d < 2 ^ W
        by_cases h43 : d.val < 43 ∨ 64 ≤ d.val
        · rw [nsc d h43]; exact hb d
        · have hv : d.val = 43 ∨ d.val = 44 ∨ d.val = 45 := by omega
          have : d = 43 ∨ d = 44 ∨ d = 45 := by
            rcases hv with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases this with rfl | rfl | rfl
          · rw [c43]; exact lt_trans hsrc ec.szW
          · rw [c44]
            exact lt_of_le_of_lt (by cases (p.gate ℓ i).sel k <;> simp [selCode])
              (const_lt 2 hW6 (by norm_num))
          · rw [c45]
            revert hselk
            cases (p.gate ℓ i).sel k with
            | al => intro _; simp [selLane]
            | sum => intro _; simp [selLane]
            | lane t => intro h; simp only [selLane]; rw [← ec.hW] at *; exact lt_trans h.2 Nat.lt_two_pow_self
end CS494S.RCE
end


