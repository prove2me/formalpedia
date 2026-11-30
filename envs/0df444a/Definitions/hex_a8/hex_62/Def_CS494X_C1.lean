-- Prove2me | Definitions.hex_a8.hex_62.Def_CS494X_C1
-- name    : CS494X_C1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:18.675761+00:00
-- url     : https://prove2.me/theorems/a862f6b4-ba5b-5329-867a-08f43357165b
-- title:
--   Catalytic sorting machine library, part C1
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
import Definitions.hex_24.hex_33.Def_CS494X_S1

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S.Net
theorem cs_succ (c0 k : ℕ) : cs c0 (k + 1) = cs c0 k + as c0 k := rfl
theorem pow_cs_succ (c0 k : ℕ) : 2 ^ cs c0 (k + 1) = 2 ^ cs c0 k * 2 ^ as c0 k := by
  rw [cs_succ, pow_add]
theorem cs_mono (c0 : ℕ) {k l : ℕ} (h : k ≤ l) : cs c0 k ≤ cs c0 l := by
  induction l with
  | zero => simp at h; subst h; rfl
  | succ l ih =>
    rcases Nat.lt_or_ge k (l + 1) with h1 | h1
    · have := ih (by omega); rw [cs_succ]; omega
    · have : k = l + 1 := by omega
      subst this; rfl
theorem wire_zero (c0 : ℕ) : ∀ k r, wire c0 k 0 r = r := by
  intro k
  induction k with
  | zero => intro r; rfl
  | succ k ih =>
    intro r
    simp only [wire, Nat.zero_div, Nat.zero_mod, ne_eq, not_true_eq_false, and_false, if_false,
      ih]
    exact Nat.div_add_mod' r _
theorem wire_step (c0 k j r : ℕ) :
    wire c0 (k + 1) (j % 4 ^ (k + 1)) (r % 2 ^ cs c0 (k + 1)) =
      (if j % 4 ^ k = 0 ∧ j / 4 ^ k % 4 ≠ 0 then
        (phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (j / 4 ^ k % 4)
            (r / 2 ^ cs c0 k % 2 ^ as c0 k * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) (r % 2 ^ cs c0 k))
          / 2 ^ cs c0 k) * 2 ^ cs c0 k +
        fout c0 k (phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (j / 4 ^ k % 4)
            (r / 2 ^ cs c0 k % 2 ^ as c0 k * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) (r % 2 ^ cs c0 k))
          % 2 ^ cs c0 k)
      else r / 2 ^ cs c0 k % 2 ^ as c0 k * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) (r % 2 ^ cs c0 k)) := by
  have e1 : j % 4 ^ (k + 1) / 4 ^ k = j / 4 ^ k % 4 := by
    rw [pow_succ]; exact Nat.mod_mul_right_div_self j _ 4
  have e2 : j % 4 ^ (k + 1) % 4 ^ k = j % 4 ^ k :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 4 (Nat.le_succ k))
  have e3 : r % 2 ^ cs c0 (k + 1) / 2 ^ cs c0 k = r / 2 ^ cs c0 k % 2 ^ as c0 k := by
    rw [pow_cs_succ]; exact Nat.mod_mul_right_div_self r _ _
  have e4 : r % 2 ^ cs c0 (k + 1) % 2 ^ cs c0 k = r % 2 ^ cs c0 k := by
    rw [pow_cs_succ]; exact Nat.mod_mul_right_mod r _ _
  show (let M := 2 ^ cs c0 k
    let s := 2 ^ as c0 k
    let φ := j % 4 ^ (k + 1) / 4 ^ k
    let j' := j % 4 ^ (k + 1) % 4 ^ k
    let inner := (r % 2 ^ cs c0 (k + 1) / M) * M + wire c0 k j' (r % 2 ^ cs c0 (k + 1) % M)
    if j' = 0 ∧ φ ≠ 0 then
      let r' := phaseMap M s φ inner
      (r' / M) * M + fout c0 k (r' % M)
    else inner) = _
  simp only [e1, e2, e3, e4]
theorem mod_split (r M s : ℕ) : r / M % s * M + r % M = r % (M * s) := by
  rw [Nat.mod_mul]; ring
theorem wire_closed (c0 K ks q φ r : ℕ) (hφ1 : 1 ≤ φ) (hφ3 : φ ≤ 3)
    (hj : 4 ^ ks * (4 * q + φ) < 4 ^ K) (hr : r < 2 ^ cs c0 K) :
    wire c0 K (4 ^ ks * (4 * q + φ)) r =
      r / 2 ^ cs c0 (ks + 1) * 2 ^ cs c0 (ks + 1) +
        ((phaseMap (2 ^ cs c0 ks) (2 ^ as c0 ks) φ (r % 2 ^ cs c0 (ks + 1)) / 2 ^ cs c0 ks) *
          2 ^ cs c0 ks +
          fout c0 ks (phaseMap (2 ^ cs c0 ks) (2 ^ as c0 ks) φ (r % 2 ^ cs c0 (ks + 1)) %
            2 ^ cs c0 ks)) := by
  set j := 4 ^ ks * (4 * q + φ) with hjdef
  set V : ℕ → ℕ := fun k => wire c0 k (j % 4 ^ k) (r % 2 ^ cs c0 k) with hV
  have hks : ks < K := by
    by_contra h
    have : 4 ^ K ≤ 4 ^ ks := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 4 ^ ks ≤ j := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hlow : ∀ k, k ≤ ks → j % 4 ^ k = 0 := by
    intro k hk
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (pow_dvd_pow 4 hk) _)
  have hdig : j / 4 ^ ks % 4 = φ := by
    rw [hjdef, Nat.mul_div_cancel_left _ (by positivity)]; omega
  have hhigh : ∀ k, ks + 1 ≤ k → j % 4 ^ k ≠ 0 := by
    intro k hk h0
    have hd : 4 ^ (ks + 1) ∣ j := (pow_dvd_pow 4 hk).trans (Nat.dvd_of_mod_eq_zero h0)
    rw [pow_succ, hjdef] at hd
    have := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 4 ^ ks)).mp hd
    omega
  set M := 2 ^ cs c0 ks
  set s := 2 ^ as c0 ks
  set M1 := 2 ^ cs c0 (ks + 1)
  have hM1 : M1 = M * s := pow_cs_succ c0 ks
  set r' := phaseMap M s φ (r % M1)
  have hV1 : V (ks + 1) = r' / M * M + fout c0 ks (r' % M) := by
    simp only [hV]
    rw [wire_step, if_pos ⟨hlow ks le_rfl, by omega⟩, hdig]
    have hin : r / M % s * M + wire c0 ks (j % 4 ^ ks) (r % M) = r % M1 := by
      rw [hlow ks le_rfl, wire_zero, mod_split, hM1]
    rw [hin]
  have hup : ∀ d, V (ks + 1 + d) = r % 2 ^ cs c0 (ks + 1 + d) / M1 * M1 + V (ks + 1) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [show r % M1 / M1 = 0 from Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
      ring
    | succ d ih =>
      have hk := hhigh (ks + 1 + d) (by omega)
      have hstep : V (ks + 1 + d + 1) =
          r / 2 ^ cs c0 (ks + 1 + d) % 2 ^ as c0 (ks + 1 + d) * 2 ^ cs c0 (ks + 1 + d) +
            V (ks + 1 + d) := by
        simp only [hV]
        rw [wire_step, if_neg (fun h => hk h.1)]
      rw [show ks + 1 + (d + 1) = ks + 1 + d + 1 by omega, hstep, ih]
      have hdv : M1 ∣ 2 ^ cs c0 (ks + 1 + d) :=
        pow_dvd_pow 2 (cs_mono c0 (by omega))
      obtain ⟨t, ht⟩ := hdv
      have hsplit : r % 2 ^ cs c0 (ks + 1 + d + 1) =
          r % 2 ^ cs c0 (ks + 1 + d) +
            2 ^ cs c0 (ks + 1 + d) * (r / 2 ^ cs c0 (ks + 1 + d) % 2 ^ as c0 (ks + 1 + d)) := by
        rw [pow_cs_succ]; exact Nat.mod_mul
      rw [hsplit, ht]
      have hM1p : 0 < M1 := by positivity
      rw [show r % (M1 * t) + M1 * t * (r / (M1 * t) % 2 ^ as c0 (ks + 1 + d)) =
          r % (M1 * t) + M1 * (t * (r / (M1 * t) % 2 ^ as c0 (ks + 1 + d))) by ring,
        Nat.add_mul_div_left _ _ hM1p]
      ring
  obtain ⟨d, hd⟩ : ∃ d, K = ks + 1 + d := ⟨K - (ks + 1), by omega⟩
  have hfin : V K = wire c0 K j r := by
    simp only [hV]
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hr]
  rw [← hfin, hd, hup d, ← hd, Nat.mod_eq_of_lt hr, hV1]
theorem fout_succ (c0 l p : ℕ) :
    fout c0 (l + 1) p =
      finalMap (2 ^ cs c0 l) (2 ^ as c0 l) p / 2 ^ cs c0 l * 2 ^ cs c0 l +
        fout c0 l (finalMap (2 ^ cs c0 l) (2 ^ as c0 l) p % 2 ^ cs c0 l) := rfl
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
def Jk (i : Wd) : Prop := 60 ≤ i.val ∧ i.val < 64
abbrev opsP (l : List Op) : Prog := seqs (l.map Prog.op)
def shR (d a k : Wd) : Prog := opsP [
  .add 62 20 k, .setDA 62, .loadD 61, .setDA 20, .loadD 60, .setDA 62, .zero 63, .storeD 63,
  .setDA 20, .storeD a, .setDA 62, .loadD 63, .storeD 61, .setDA 20, .storeD 60, .copy d 63]
def shL (d a k : Wd) : Prog := opsP [
  .add 62 20 k, .setDA 62, .loadD 61, .setDA 20, .loadD 60, .zero 63, .storeD 63,
  .setDA 62, .storeD a, .setDA 20, .loadD 63, .setDA 62, .storeD 61, .setDA 20, .storeD 60,
  .copy d 63]
def Frm (D : Wd → Prop) (st s : St) : Prop :=
  (∀ i, ¬ D i → s.w i = st.w i) ∧ s.dirty = st.dirty ∧ s.ia = st.ia ∧ s.stk = st.stk
theorem Frm.refl (D : Wd → Prop) (st : St) : Frm D st st := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
theorem Frm.trans {D : Wd → Prop} {a b c : St} (h1 : Frm D a b) (h2 : Frm D b c) : Frm D a c :=
  ⟨fun i hi => (h2.1 i hi).trans (h1.1 i hi), h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.trans h1.2.2.2⟩
theorem Frm.mono {D D' : Wd → Prop} {a b : St} (h : Frm D a b) (hm : ∀ i, D i → D' i) :
    Frm D' a b := ⟨fun i hi => h.1 i (fun h' => hi (hm i h')), h.2⟩
theorem jk_ne {i : Wd} (h : ¬ Jk i) : i ≠ 60 ∧ i ≠ 61 ∧ i ≠ 62 ∧ i ≠ 63 := by
  unfold Jk at h
  refine ⟨ne_of_val ?_, ne_of_val ?_, ne_of_val ?_, ne_of_val ?_⟩ <;> simp <;> omega
variable {x : List Bool} {W S : ℕ}
theorem shR_fw (d a k : Wd) (ha : ¬ Jk a) {st : St} (hA : st.w a < 2 ^ W)
    (hl : st.w 20 + st.w k + W ≤ st.dirty.length) (hlt : st.dirty.length < 2 ^ W) :
    Fw x W S (shR d a k) st
      (fun s => s.w d = st.w a >>> st.w k ∧ Frm (fun i => i = d ∨ Jk i) st s ∧ s.da = st.w 20)
      (16 * opCost W S) := by
  refine fw_mono (fw_ops _ rfl (by simp) st) ?_ le_rfl
  rintro s rfl
  have hm : (st.w 20 + st.w k) % 2 ^ W = st.w 20 + st.w k := Nat.mod_eq_of_lt (by omega)
  obtain ⟨ha1, ha2, ha3, ha4⟩ := jk_ne ha
  simp [applyAll_cons, applyAll_nil, Op.apply, hm, ha1, ha2, ha3, ha4, shr_restore]
  refine ⟨shr_tape _ _ _ _ hA (by omega), ?_⟩
  refine ⟨fun i hi => ?_, rfl, rfl, rfl⟩
  have hi' : i ≠ d ∧ ¬ Jk i := by simpa [not_or] using hi
  obtain ⟨e1, e2, e3, e4⟩ := jk_ne hi'.2
  simp [hi'.1, e1, e2, e3, e4]
theorem shL_fw (d a k : Wd) (ha : ¬ Jk a) {st : St}
    (hl : st.w 20 + st.w k + W ≤ st.dirty.length) (hlt : st.dirty.length < 2 ^ W) :
    Fw x W S (shL d a k) st
      (fun s => s.w d = (st.w a <<< st.w k) % 2 ^ W ∧ Frm (fun i => i = d ∨ Jk i) st s ∧
        s.da = st.w 20)
      (16 * opCost W S) := by
  refine fw_mono (fw_ops _ rfl (by simp) st) ?_ le_rfl
  rintro s rfl
  have hm : (st.w 20 + st.w k) % 2 ^ W = st.w 20 + st.w k := Nat.mod_eq_of_lt (by omega)
  obtain ⟨ha1, ha2, ha3, ha4⟩ := jk_ne ha
  simp [applyAll_cons, applyAll_nil, Op.apply, hm, ha1, ha2, ha3, ha4, shl_restore]
  refine ⟨shl_tape _ _ _ _ (by omega), ?_⟩
  refine ⟨fun i hi => ?_, rfl, rfl, rfl⟩
  have hi' : i ≠ d ∧ ¬ Jk i := by simpa [not_or] using hi
  obtain ⟨e1, e2, e3, e4⟩ := jk_ne hi'.2
  simp [hi'.1, e1, e2, e3, e4]
theorem shR_val (a k : ℕ) : a >>> k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k
theorem shL_val {a k : ℕ} (h : a * 2 ^ k < 2 ^ W) : (a <<< k) % 2 ^ W = a * 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
def pw (d k : Wd) : Prog := .seq (opsP [.zero d, .inc d]) (shL d d k)
theorem pw_fw (d k : Wd) (hd : ¬ Jk d) (hdk : d ≠ k) (hd20 : d ≠ 20) {st : St} (hW : st.w k < W)
    (hl : st.w 20 + st.w k + W ≤ st.dirty.length) (hlt : st.dirty.length < 2 ^ W) :
    Fw x W S (pw d k) st
      (fun s => s.w d = 2 ^ st.w k ∧ Frm (fun i => i = d ∨ Jk i) st s ∧ s.da = st.w 20)
      (18 * opCost W S) := by
  have e : 18 * opCost W S = 2 * opCost W S + 16 * opCost W S := by ring
  rw [e]
  refine fw_seq (fw_ops _ rfl (by simp) st) ?_
  rintro s rfl
  have h1 : (0 + 1) % 2 ^ W = 1 := by
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  set s1 := applyAll x W [.zero d, .inc d] st with hs1
  have hs1d : s1.w d = 1 := by simp [hs1, applyAll_cons, Op.apply, h1]
  have hs1k : s1.w k = st.w k := by simp [hs1, applyAll_cons, Op.apply, Ne.symm hdk]
  have hs120 : s1.w 20 = st.w 20 := by simp [hs1, applyAll_cons, Op.apply, Ne.symm hd20]
  have hdl : s1.dirty = st.dirty := by simp [hs1, applyAll_cons, Op.apply]
  refine fw_mono (shL_fw d d k hd (by rw [hs1k, hdl, hs120]; exact hl)
    (by rw [hdl]; exact hlt)) ?_ le_rfl
  rintro s2 ⟨h2d, h2f, h2da⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h2d, hs1d, hs1k, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hW)]
  · refine Frm.trans ⟨fun i hi => ?_, by simp [hs1, applyAll_cons, Op.apply],
      by simp [hs1, applyAll_cons, Op.apply], by simp [hs1, applyAll_cons, Op.apply]⟩ h2f
    have : i ≠ d := fun e => hi (Or.inl e)
    simp [hs1, applyAll_cons, Op.apply, this]
  · rw [h2da, hs120]
def OkOp (D : Wd → Prop) : Op → Prop
  | .zero d | .inc d | .dec d | .add d _ _ | .sub d _ _ | .copy d _ | .shl d _ | .shr d _
  | .band d _ _ | .bor d _ _ | .bxor d _ _ | .lt d _ _ | .eqz d _ | .nez d _ | .getIA d
  | .getDA d | .readIn d | .readD d | .loadIn d | .loadD d => D d
  | .setDA _ => True
  | .incDA => True
  | _ => False
theorem frm_op (D : Wd → Prop) (o : Op) (h : OkOp D o) (st : St) :
    Frm D st (o.apply x W st) := by
  cases o <;> simp only [OkOp] at h
  all_goals first
    | exact False.elim h
    | (refine ⟨fun i hi => ?_, rfl, rfl, rfl⟩
       simp only [Op.apply, set_w]
       exact if_neg (fun (e : i = _) => hi (e ▸ h)))
    | exact ⟨fun i _ => rfl, rfl, rfl, rfl⟩
theorem frm_ops (D : Wd → Prop) (l : List Op) (h : ∀ o ∈ l, OkOp D o) (st : St) :
    Frm D st (applyAll x W l st) := by
  induction l generalizing st with
  | nil => exact Frm.refl _ _
  | cons o l ih =>
    exact (frm_op D o (h o (by simp)) st).trans (ih (fun o' h' => h o' (by simp [h'])) _)

end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def Cx (W : ℕ) (st : St) : Prop := st.w 20 + 2 * W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ W
theorem Cx.frm {D : Wd → Prop} (h20 : ¬ D 20) {st s : St} (hc : Cx W st) (hf : Frm D st s) :
    Cx W s := by
  obtain ⟨h1, h2⟩ := hc
  rw [Cx, hf.2.1, hf.1 20 h20]; exact ⟨h1, h2⟩
theorem shR_c (d a k : Wd) (ha : ¬ Jk a) {st : St} (hA : st.w a < 2 ^ W) (hk : st.w k ≤ W)
    (hc : Cx W st) :
    Fw x W S (shR d a k) st
      (fun s => s.w d = st.w a / 2 ^ st.w k ∧ Frm (fun i => i = d ∨ Jk i) st s) (16 * opCost W S) :=
  fw_mono (shR_fw d a k ha hA (by have := hc.1; omega) hc.2)
    (fun s h => ⟨by rw [h.1, shR_val], h.2.1⟩) le_rfl
theorem shL_c (d a k : Wd) (ha : ¬ Jk a) {st : St} (hv : st.w a * 2 ^ st.w k < 2 ^ W)
    (hk : st.w k ≤ W) (hc : Cx W st) :
    Fw x W S (shL d a k) st
      (fun s => s.w d = st.w a * 2 ^ st.w k ∧ Frm (fun i => i = d ∨ Jk i) st s) (16 * opCost W S) :=
  fw_mono (shL_fw d a k ha (by have := hc.1; omega) hc.2)
    (fun s h => ⟨by rw [h.1, shL_val hv], h.2.1⟩) le_rfl
theorem pw_c (d k : Wd) (hd : ¬ Jk d) (hdk : d ≠ k) (hd20 : d ≠ 20) {st : St} (hW : st.w k < W)
    (hc : Cx W st) :
    Fw x W S (pw d k) st
      (fun s => s.w d = 2 ^ st.w k ∧ Frm (fun i => i = d ∨ Jk i) st s) (18 * opCost W S) :=
  fw_mono (pw_fw d k hd hdk hd20 hW (by have := hc.1; omega) hc.2)
    (fun s h => ⟨h.1, h.2.1⟩) le_rfl
theorem frm_ops' (D : Wd → Prop) (l : List Op) (h : ∀ o ∈ l, OkOp D o) (st : St) :
    Frm D st (applyAll x W l st) := frm_ops D l h st
theorem Frm.w {D : Wd → Prop} {st s : St} (h : Frm D st s) (i : Wd) (hi : ¬ D i) :
    s.w i = st.w i := h.1 i hi
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
def incsL (d : Wd) : ℕ → List Op
  | 0 => []
  | c + 1 => incsL d c ++ [.inc d]
def divPre : Prog := opsP ([.copy 53 40, .dec 53, .zero 54] ++ incsL 54 19 ++
  [.zero 55, .lt 56 53 54, .eqz 56 56])
def divL1 : Prog := .loop 56 (opsP [.shl 54 54, .inc 55, .lt 56 53 54, .eqz 56 56])
def divMid : Prog := opsP [.zero 46, .nez 58 55]
def divBody : Prog := .seq (opsP [.dec 55, .shr 54 54, .shl 46 46, .lt 57 53 54, .eqz 57 57])
  (.seq (.ite 57 (opsP [.sub 53 53 54, .inc 46]) (opsP [.copy 57 57])) (opsP [.nez 58 55]))
def divProg : Prog :=
  .seq divPre (.seq divL1 (.seq divMid (.seq (.loop 58 divBody) (opsP [.copy 47 53, .inc 47]))))
def DivW (i : Wd) : Prop := i = 46 ∨ i = 47 ∨ (53 ≤ i.val ∧ i.val < 59)
variable {x : List Bool} {W S : ℕ}
theorem applyAll_append (l1 l2 : List Op) (st : St) :
    applyAll x W (l1 ++ l2) st = applyAll x W l2 (applyAll x W l1 st) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons o l ih => exact ih _
theorem incsL_apply (d : Wd) (c : ℕ) (st : St) (h : st.w d + c < 2 ^ W) :
    applyAll x W (incsL d c) st = st.set d (st.w d + c) := by
  induction c with
  | zero => cases st; simp [incsL, St.set]
  | succ c ih =>
    simp only [incsL]
    rw [applyAll_append, ih (by omega)]
    simp only [applyAll_cons, applyAll_nil, Op.apply, set_w, if_true]
    rw [Nat.mod_eq_of_lt (by omega)]
    cases st; simp [St.set, Function.update_idem]; ring_nf
theorem incsL_length (d : Wd) (c : ℕ) : (incsL d c).length = c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [incsL, ih]
theorem incsL_noStk (d : Wd) (c : ℕ) : (incsL d c).all (fun o => !isStk o) = true := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [incsL, List.all_append, ih, Bool.true_and]; rfl
theorem div_lt_pow_log (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
theorem divW_ok (l : List Op) (h : ∀ o ∈ l, OkOp DivW o) (st : St) :
    Frm DivW st (applyAll x W l st) := frm_ops DivW l h st
theorem two_pow_le_log {e n : ℕ} (h : 19 * 2 ^ e ≤ n) : e ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)
theorem divProg_fw {st : St} (hl : 1 ≤ st.w 40) (hW : 64 * st.w 40 < 2 ^ W) :
    Fw x W S divProg st
      (fun s => s.w 46 = (st.w 40 - 1) / 19 ∧ s.w 47 = (st.w 40 - 1) % 19 + 1 ∧
        Frm DivW st s)
      (1000 * (Nat.log 2 (st.w 40) + 2) * (opCost W S + ctlCost)) := by
  set n := st.w 40 - 1 with hn
  have hW1 : 1 ≤ W := by
    by_contra h
    have : W = 0 := by omega
    subst this; simp at hW; omega
  have hnW : 64 * (n + 1) < 2 ^ W := by omega
  have hdec : (st.w 40 + (2 ^ W - 1)) % 2 ^ W = n := by rw [dec_mod hl (by omega)]
  have hco : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
  have hlogn : Nat.log 2 n ≤ Nat.log 2 (st.w 40) := Nat.log_mono_right (by omega)
  have hpre : Fw x W S divPre st (fun s => s.w 53 = n ∧ s.w 54 = 19 * 2 ^ s.w 55 ∧
      s.w 56 = (if 19 * 2 ^ s.w 55 ≤ n then 1 else 0) ∧ (s.w 55 = 0 ∨ 19 * 2 ^ (s.w 55 - 1) ≤ n) ∧
      Frm DivW st s ∧ s.w 55 = 0) (25 * opCost W S) := by
    have hstk : ([.copy 53 40, .dec 53, .zero 54] ++ incsL 54 19 ++
        [.zero 55, .lt 56 53 54, .eqz 56 56] : List Op).all (fun o => !isStk o) = true := by
      simp only [List.all_append, incsL_noStk, Bool.and_true, Bool.true_and]; rfl
    refine fw_mono (fw_ops _ hstk (by simp) st) ?_ ?_
    · rintro s rfl
      have hs : applyAll x W ([.copy 53 40, .dec 53, .zero 54] ++ incsL 54 19 ++
          [.zero 55, .lt 56 53 54, .eqz 56 56]) st =
          applyAll x W [.zero 55, .lt 56 53 54, .eqz 56 56]
            ((applyAll x W [.copy 53 40, .dec 53, .zero 54] st).set 54 19) := by
        rw [applyAll_append, applyAll_append, incsL_apply 54 19 _
          (by simp [applyAll_cons, Op.apply]; omega)]
        simp [applyAll_cons, Op.apply]
      rw [hs]
      refine ⟨by simp [applyAll_cons, Op.apply, hdec], by simp [applyAll_cons, Op.apply],
        ?_, by simp [applyAll_cons, Op.apply], ?_, by simp [applyAll_cons, Op.apply]⟩
      · simp [applyAll_cons, Op.apply, hdec]
      · rw [← hs]
        exact divW_ok _ (by simp [OkOp, DivW, incsL]) st
    · simp [incsL_length]
  have hL1 : ∀ s0, (s0.w 53 = n ∧ s0.w 54 = 19 * 2 ^ s0.w 55 ∧
      s0.w 56 = (if 19 * 2 ^ s0.w 55 ≤ n then 1 else 0) ∧ (s0.w 55 = 0 ∨ 19 * 2 ^ (s0.w 55 - 1) ≤ n) ∧
      Frm DivW st s0) → s0.w 55 = 0 →
      Fw x W S divL1 s0 (fun s => s.w 53 = n ∧ s.w 54 = 19 * 2 ^ s.w 55 ∧
        n < 19 * 2 ^ s.w 55 ∧ s.w 55 ≤ Nat.log 2 n + 1 ∧ 19 * 2 ^ s.w 55 ≤ 2 * n + 38 ∧
        Frm DivW st s)
        ((Nat.log 2 n + 2) * (4 * opCost W S + ctlCost)) := by
    intro s0 hI h0
    unfold divL1
    refine fw_mono (fw_loop (k := 56) (fun s => s.w 53 = n ∧ s.w 54 = 19 * 2 ^ s.w 55 ∧
      s.w 56 = (if 19 * 2 ^ s.w 55 ≤ n then 1 else 0) ∧ (s.w 55 = 0 ∨ 19 * 2 ^ (s.w 55 - 1) ≤ n) ∧
      Frm DivW st s) (fun s => Nat.log 2 n + 1 - s.w 55) (4 * opCost W S) hI ?_) ?_ (by simp [h0])
    · rintro s ⟨h53, h54, h56, h55, hf⟩ hc
      have hle : 19 * 2 ^ s.w 55 ≤ n := by
        by_contra hc'; rw [h56, if_neg hc'] at hc; simp at hc
      have he := two_pow_le_log hle
      have hpe : 2 ^ s.w 55 ≤ n := by omega
      have hb1 : 2 * s.w 54 < 2 ^ W := by omega
      have hb2 : s.w 55 + 1 < 2 ^ W := by
        have : s.w 55 < 2 ^ s.w 55 := Nat.lt_two_pow_self
        omega
      refine fw_mono (fw_ops [.shl 54 54, .inc 55, .lt 56 53 54, .eqz 56 56] rfl (by simp) s) ?_
        (by simp)
      rintro s' rfl
      have e55 : (applyAll x W [.shl 54 54, .inc 55, .lt 56 53 54, .eqz 56 56] s).w 55 =
          s.w 55 + 1 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp only [Nat.mod_eq_of_lt hb2]
      have e54 : (applyAll x W [.shl 54 54, .inc 55, .lt 56 53 54, .eqz 56 56] s).w 54 =
          2 * s.w 54 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp only [Nat.mod_eq_of_lt hb1]
      have e53 : (applyAll x W [.shl 54 54, .inc 55, .lt 56 53 54, .eqz 56 56] s).w 53 =
          s.w 53 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have e56 : (applyAll x W [.shl 54 54, .inc 55, .lt 56 53 54, .eqz 56 56] s).w 56 =
          if 2 * s.w 54 ≤ s.w 53 then 1 else 0 := by
        ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp only [Nat.mod_eq_of_lt hb1]; split_ifs <;> omega
      rw [h54] at e54
      rw [h53] at e53 e56
      rw [e53, e54, e55, e56, h54]
      refine ⟨⟨rfl, by rw [pow_succ]; ring, ?_, Or.inr (by simpa using hle),
        hf.trans (divW_ok _ (by simp [OkOp, DivW]) s)⟩, by omega⟩
      rw [pow_succ]; split_ifs <;> first | rfl | omega
    · rintro s ⟨⟨h53, h54, h56, h55, hf⟩, hc⟩
      have hlt : n < 19 * 2 ^ s.w 55 := by
        by_contra hc'; rw [h56, if_pos (by omega)] at hc; simp at hc
      refine ⟨h53, h54, hlt, ?_, ?_, hf⟩
      · rcases h55 with h | h
        · omega
        · have := two_pow_le_log h; omega
      · rcases h55 with h | h
        · rw [h]; simp
        · obtain ⟨e, he⟩ : ∃ e, s.w 55 = e + 1 ∨ s.w 55 = 0 := ⟨s.w 55 - 1, by omega⟩
          rcases he with he | he
          · rw [he] at h ⊢; rw [pow_succ]; simp at h; omega
          · rw [he]; simp
  have hL2 : ∀ s0, (s0.w 54 = 19 * 2 ^ s0.w 55 ∧ s0.w 53 < s0.w 54 ∧
      n = s0.w 46 * s0.w 54 + s0.w 53 ∧ s0.w 58 = (if s0.w 55 = 0 then 0 else 1) ∧
      19 * 2 ^ s0.w 55 ≤ 2 * n + 38 ∧ Frm DivW st s0) → s0.w 55 ≤ Nat.log 2 n + 1 →
      Fw x W S (.loop 58 divBody) s0 (fun s => s.w 46 = n / 19 ∧ s.w 53 = n % 19 ∧ Frm DivW st s)
        ((Nat.log 2 n + 2) * (8 * opCost W S + ctlCost + ctlCost)) := by
    intro s0 hI he0
    refine fw_mono (fw_loop (k := 58) (fun s => s.w 54 = 19 * 2 ^ s.w 55 ∧ s.w 53 < s.w 54 ∧
      n = s.w 46 * s.w 54 + s.w 53 ∧ s.w 58 = (if s.w 55 = 0 then 0 else 1) ∧
      19 * 2 ^ s.w 55 ≤ 2 * n + 38 ∧ Frm DivW st s) (fun s => s.w 55)
      (8 * opCost W S + ctlCost) hI ?_) ?_ (Nat.mul_le_mul_right _ (by omega))
    · rintro s ⟨h54, h53, hn', h58, hbd, hf⟩ hc
      have he : s.w 55 ≠ 0 := by
        intro h; rw [h58, if_pos h] at hc; simp at hc
      obtain ⟨e, he'⟩ : ∃ e, s.w 55 = e + 1 := ⟨s.w 55 - 1, by omega⟩
      have hD : s.w 54 = 2 * (19 * 2 ^ e) := by rw [h54, he', pow_succ]; ring
      have hq : s.w 46 * (2 * (19 * 2 ^ e)) ≤ n := by rw [← hD]; omega
      have hq2 : 2 * s.w 46 ≤ n := by
        have : 2 * s.w 46 ≤ s.w 46 * (2 * (19 * 2 ^ e)) := by
          have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
          nlinarith
        omega
      have hb : s.w 55 < 2 ^ W := by
        have : s.w 55 < 2 ^ s.w 55 := Nat.lt_two_pow_self
        omega
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W
          [Op.dec 55, .shr 54 54, .shl 46 46, .lt 57 53 54, .eqz 57 57] s := ⟨_, rfl⟩
      have e55 : s1.w 55 = e := by
        rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [dec_mod (by omega) hb]; omega
      have e54 : s1.w 54 = 19 * 2 ^ e := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [hD]; omega
      have e46 : s1.w 46 = 2 * s.w 46 := by
        rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [Nat.mod_eq_of_lt (by omega)]
      have e53 : s1.w 53 = s.w 53 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have e57 : s1.w 57 % 2 = 1 ↔ 19 * 2 ^ e ≤ s.w 53 := by
        rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [hD, Nat.mul_div_cancel_left _ (by norm_num)]
        by_cases h : s.w 53 < 19 * 2 ^ e <;> simp [h] <;> omega
      have f1 : Frm DivW st s1 := by
        rw [hs1]; exact hf.trans (divW_ok _ (by simp [OkOp, DivW]) s)
      have hcost : 8 * opCost W S + ctlCost = 5 * opCost W S + ((2 * opCost W S + ctlCost) +
          1 * opCost W S) := by ring
      rw [hcost]
      unfold divBody
      refine fw_seq (fw_mono (fw_ops [Op.dec 55, .shr 54 54, .shl 46 46, .lt 57 53 54, .eqz 57 57]
        rfl (by simp) s) (fun s' h => h) le_rfl) ?_
      rintro _ rfl
      rw [← hs1]
      have hite : Fw x W S (.ite 57 (opsP [.sub 53 53 54, .inc 46]) (opsP [.copy 57 57])) s1
          (fun s2 => s2.w 54 = 19 * 2 ^ e ∧ s2.w 55 = e ∧ s2.w 53 < 19 * 2 ^ e ∧
            n = s2.w 46 * (19 * 2 ^ e) + s2.w 53 ∧ Frm DivW st s2)
          (2 * opCost W S + ctlCost) := by
        refine fw_ite ?_ ?_
        · intro h1
          have hge : 19 * 2 ^ e ≤ s.w 53 := e57.mp h1
          have hlt53 : s.w 53 < 2 ^ W := by omega
          have hq3 : 2 * s.w 46 + 1 < 2 ^ W := by omega
          refine fw_mono (fw_ops [.sub 53 53 54, .inc 46] rfl (by simp) s1) ?_ le_rfl
          rintro s2 rfl
          have g53 : (applyAll x W [.sub 53 53 54, .inc 46] s1).w 53 = s.w 53 - 19 * 2 ^ e := by
            ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [e53, e54, sub_mod_eq hge hlt53]
          have g46 : (applyAll x W [.sub 53 53 54, .inc 46] s1).w 46 = 2 * s.w 46 + 1 := by
            ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [e46, Nat.mod_eq_of_lt hq3]
          have g54 : (applyAll x W [.sub 53 53 54, .inc 46] s1).w 54 = 19 * 2 ^ e := by
            ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e54
          have g55 : (applyAll x W [.sub 53 53 54, .inc 46] s1).w 55 = e := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e55
          rw [g53, g46, g54, g55]
          refine ⟨rfl, rfl, by omega, ?_, f1.trans (divW_ok _ (by simp [OkOp, DivW]) s1)⟩
          rw [hD] at hn'; rw [add_mul, one_mul]
          have : s.w 46 * (2 * (19 * 2 ^ e)) = 2 * s.w 46 * (19 * 2 ^ e) := by ring
          omega
        · intro h0
          have hlt' : s.w 53 < 19 * 2 ^ e := by
            by_contra h'; have := e57.mpr (by omega); omega
          refine fw_mono (fw_ops [.copy 57 57] rfl (by simp) s1) ?_ (by simp; omega)
          rintro s2 rfl
          have g53 : (applyAll x W [.copy 57 57] s1).w 53 = s.w 53 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e53
          have g46 : (applyAll x W [.copy 57 57] s1).w 46 = 2 * s.w 46 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e46
          have g54 : (applyAll x W [.copy 57 57] s1).w 54 = 19 * 2 ^ e := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e54
          have g55 : (applyAll x W [.copy 57 57] s1).w 55 = e := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e55
          rw [g53, g46, g54, g55]
          refine ⟨rfl, rfl, hlt', ?_, f1.trans (divW_ok _ (by simp [OkOp, DivW]) s1)⟩
          rw [hD] at hn'
          have : s.w 46 * (2 * (19 * 2 ^ e)) = 2 * s.w 46 * (19 * 2 ^ e) := by ring
          omega
      refine fw_seq hite ?_
      rintro s2 ⟨h54', h55', h53', hn2, hf2⟩
      refine fw_mono (fw_ops [.nez 58 55] rfl (by simp) s2) ?_ (by simp)
      rintro s3 rfl
      have g53 : (applyAll x W [.nez 58 55] s2).w 53 = s2.w 53 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have g46 : (applyAll x W [.nez 58 55] s2).w 46 = s2.w 46 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have g54 : (applyAll x W [.nez 58 55] s2).w 54 = s2.w 54 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have g55 : (applyAll x W [.nez 58 55] s2).w 55 = s2.w 55 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have g58 : (applyAll x W [.nez 58 55] s2).w 58 = if s2.w 55 = 0 then 0 else 1 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      rw [g53, g46, g54, g55, g58, h54', h55']
      refine ⟨⟨rfl, h53', hn2, rfl, ?_, hf2.trans (divW_ok _ (by simp [OkOp, DivW]) s2)⟩, by omega⟩
      rw [he', pow_succ] at hbd; omega
    · rintro s ⟨⟨h54, h53, hn', h58, _, hf⟩, hc⟩
      have he : s.w 55 = 0 := by
        by_contra h; rw [h58, if_neg h] at hc; simp at hc
      rw [he] at h54; simp only [pow_zero, mul_one] at h54
      rw [h54] at h53 hn'
      refine ⟨?_, ?_, hf⟩
      · rw [hn']; omega
      · rw [hn']; omega
  have hfin : ∀ s4, (s4.w 46 = n / 19 ∧ s4.w 53 = n % 19 ∧ Frm DivW st s4) →
      Fw x W S (opsP [.copy 47 53, .inc 47]) s4
        (fun s => s.w 46 = n / 19 ∧ s.w 47 = n % 19 + 1 ∧ Frm DivW st s) (2 * opCost W S) := by
    rintro s4 ⟨h46, h53, hf⟩
    refine fw_mono (fw_ops [.copy 47 53, .inc 47] rfl (by simp) s4) ?_ (by simp)
    rintro s5 rfl
    have hm : n % 19 + 1 < 2 ^ W := by omega
    have g46 : (applyAll x W [.copy 47 53, .inc 47] s4).w 46 = n / 19 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h46
    have g47 : (applyAll x W [.copy 47 53, .inc 47] s4).w 47 = n % 19 + 1 := by
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [h53, Nat.mod_eq_of_lt hm]
    exact ⟨g46, g47, hf.trans (divW_ok _ (by simp [OkOp, DivW]) s4)⟩
  have hmid : ∀ s2, (s2.w 53 = n ∧ s2.w 54 = 19 * 2 ^ s2.w 55 ∧
        n < 19 * 2 ^ s2.w 55 ∧ s2.w 55 ≤ Nat.log 2 n + 1 ∧ 19 * 2 ^ s2.w 55 ≤ 2 * n + 38 ∧
        Frm DivW st s2) →
      Fw x W S divMid s2 (fun s => (s.w 54 = 19 * 2 ^ s.w 55 ∧ s.w 53 < s.w 54 ∧
        n = s.w 46 * s.w 54 + s.w 53 ∧ s.w 58 = (if s.w 55 = 0 then 0 else 1) ∧
        19 * 2 ^ s.w 55 ≤ 2 * n + 38 ∧ Frm DivW st s) ∧ s.w 55 ≤ Nat.log 2 n + 1)
        (2 * opCost W S) := by
    rintro s2 ⟨h53, h54, hlt, hle, hbd, hf⟩
    refine fw_mono (fw_ops [.zero 46, .nez 58 55] rfl (by simp) s2) ?_ (by simp)
    rintro s3 rfl
    have g53 : (applyAll x W [.zero 46, .nez 58 55] s2).w 53 = n := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h53
    have g46 : (applyAll x W [.zero 46, .nez 58 55] s2).w 46 = 0 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    have g54 : (applyAll x W [.zero 46, .nez 58 55] s2).w 54 = s2.w 54 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    have g55 : (applyAll x W [.zero 46, .nez 58 55] s2).w 55 = s2.w 55 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    have g58 : (applyAll x W [.zero 46, .nez 58 55] s2).w 58 =
        if s2.w 55 = 0 then 0 else 1 := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    rw [g53, g46, g54, g55, g58, h54]
    exact ⟨⟨rfl, hlt, by simp, rfl, hbd, hf.trans (divW_ok _ (by simp [OkOp, DivW]) s2)⟩, hle⟩
  unfold divProg
  have hc1 : (Nat.log 2 n + 2) * (4 * opCost W S + ctlCost) ≤
      4 * ((Nat.log 2 (st.w 40) + 2) * (opCost W S + ctlCost)) := by
    calc (Nat.log 2 n + 2) * (4 * opCost W S + ctlCost)
        ≤ (Nat.log 2 (st.w 40) + 2) * (4 * (opCost W S + ctlCost)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hc2 : (Nat.log 2 n + 2) * (8 * opCost W S + ctlCost + ctlCost) ≤
      9 * ((Nat.log 2 (st.w 40) + 2) * (opCost W S + ctlCost)) := by
    calc (Nat.log 2 n + 2) * (8 * opCost W S + ctlCost + ctlCost)
        ≤ (Nat.log 2 (st.w 40) + 2) * (9 * (opCost W S + ctlCost)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hc3 : opCost W S ≤ (Nat.log 2 (st.w 40) + 2) * (opCost W S + ctlCost) := by
    calc opCost W S ≤ 1 * (opCost W S + ctlCost) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hc : 1000 * (Nat.log 2 (st.w 40) + 2) * (opCost W S + ctlCost) =
      1000 * ((Nat.log 2 (st.w 40) + 2) * (opCost W S + ctlCost)) := by ring
  rw [hc]
  refine fw_mono (fw_seq hpre fun s1 h1 => fw_seq (hL1 s1 ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
    h1.2.2.2.2.1⟩ h1.2.2.2.2.2) fun s2 h2 => fw_seq (hmid s2 h2) fun s3 h3 =>
    fw_seq (hL2 s3 h3.1 h3.2) fun s4 h4 => hfin s4 h4) (fun s h => h) (by omega)
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
abbrev U (W S : ℕ) : ℕ := opCost W S + ctlCost
theorem dec2_mod {v W : ℕ} (h1 : 2 ≤ v) (h2 : v < 2 ^ W) :
    ((v + (2 ^ W - 1)) % 2 ^ W + (2 ^ W - 1)) % 2 ^ W = v - 2 := by
  rw [dec_mod (by omega) h2, dec_mod (by omega) (by omega)]; omega
theorem ctl_le_op : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
def csProg : Prog := .seq (opsP [.copy 49 8, .copy 48 50, .nez 47 48])
  (.loop 47 (opsP [.dec 48, .copy 43 49, .dec 43, .dec 43, .shr 43 43, .add 49 49 43, .nez 47 48]))
def CsW (i : Wd) : Prop := i = 43 ∨ i = 47 ∨ i = 48 ∨ i = 49
theorem csProg_fw {st : St} (h8 : 2 ≤ st.w 8) (h50 : st.w 50 < 2 ^ W)
    (hb : Net.cs (st.w 8) (st.w 50) < 2 ^ W) :
    Fw x W S csProg st (fun s => s.w 49 = Net.cs (st.w 8) (st.w 50) ∧ Frm CsW st s)
      ((st.w 50 + 2) * (8 * U W S)) := by
  set l := st.w 50
  set c0 := st.w 8
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hcost : 3 * opCost W S + (l + 1) * (7 * opCost W S + ctlCost) ≤ (l + 2) * (8 * U W S) := by
    have h1 : (l + 1) * (7 * opCost W S + ctlCost) ≤ (l + 1) * (8 * U W S) :=
      Nat.mul_le_mul_left _ (by simp only [U]; omega)
    have h2 : 3 * opCost W S ≤ 8 * U W S := by simp only [U]; omega
    have : (l + 2) * (8 * U W S) = (l + 1) * (8 * U W S) + 8 * U W S := by ring
    omega
  refine fw_mono (fw_seq (fw_ops [.copy 49 8, .copy 48 50, .nez 47 48] rfl (by simp) st) ?_)
    (fun s h => h) hcost
  rintro s0 rfl
  have e0 : (applyAll x W [.copy 49 8, .copy 48 50, .nez 47 48] st).w 48 = l := by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  refine fw_mono (fw_loop (k := 47) (fun s => s.w 49 = Net.cs c0 (l - s.w 48) ∧ s.w 48 ≤ l ∧
      s.w 47 = (if s.w 48 = 0 then 0 else 1) ∧ Frm CsW st s) (fun s => s.w 48)
      (7 * opCost W S) ?_ ?_) ?_ (by rw [e0])
  · refine ⟨?_, ?_, ?_, frm_ops _ _ (by simp [OkOp, CsW]) st⟩
    · rw [e0]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [Nat.sub_self]; rfl
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [l]
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
  · rintro s ⟨h49, h48, h47, hf⟩ hc
    have hm : s.w 48 ≠ 0 := by intro h; rw [h47, if_pos h] at hc; simp at hc
    have hcs := Net.cs_ge c0 (l - s.w 48)
    have hmono : Net.cs c0 (l - s.w 48 + 1) ≤ Net.cs c0 l := cs_mono c0 (by omega)
    have hcl : Net.cs c0 (l - s.w 48) < 2 ^ W := by
      have := cs_mono c0 (show l - s.w 48 ≤ l by omega); omega
    refine fw_mono (fw_ops _ rfl (by simp) s) ?_ le_rfl
    rintro s' rfl
    have e48 : (applyAll x W [.dec 48, .copy 43 49, .dec 43, .dec 43, .shr 43 43, .add 49 49 43,
        .nez 47 48] s).w 48 = s.w 48 - 1 := by
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact dec_mod (by omega) (by omega)
    have e49 : (applyAll x W [.dec 48, .copy 43 49, .dec 43, .dec 43, .shr 43 43, .add 49 49 43,
        .nez 47 48] s).w 49 = Net.cs c0 (l - (s.w 48 - 1)) := by
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      have hs : Net.cs c0 (l - s.w 48 + 1) =
          Net.cs c0 (l - s.w 48) + (Net.cs c0 (l - s.w 48) - 2) / 2 := rfl
      rw [h49, dec2_mod (by omega) hcl, show l - (s.w 48 - 1) = l - s.w 48 + 1 by omega, hs]
      rw [Nat.mod_eq_of_lt (by omega)]
    have e47 : (applyAll x W [.dec 48, .copy 43 49, .dec 43, .dec 43, .shr 43 43, .add 49 49 43,
        .nez 47 48] s).w 47 = if s.w 48 - 1 = 0 then 0 else 1 := by
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [dec_mod (by omega) (by omega)]
    rw [e48, e49, e47]
    exact ⟨⟨rfl, by omega, rfl, hf.trans (frm_ops _ _ (by simp [OkOp, CsW]) s)⟩, by omega⟩
  · rintro s ⟨⟨h49, h48, h47, hf⟩, hc⟩
    have : s.w 48 = 0 := by
      by_contra h; rw [h47, if_neg h] at hc; simp at hc
    rw [this, Nat.sub_zero] at h49
    exact ⟨h49, hf⟩
def fmA : Prog := opsP [.copy 47 49, .dec 47, .dec 47, .shr 47 47, .copy 48 49, .dec 48]
def fmB : Prog := .seq (opsP [.add 48 49 47]) (.seq (pw 47 48) (.seq (opsP [.sub 48 47 43,
  .lt 48 51 48]) (.ite 48 (opsP [.add 51 51 43]) (opsP [.add 51 51 43, .add 51 51 43, .sub 51 51 47]))))
def fmC : Prog := opsP [.add 47 43 43, .dec 47, .band 43 51 47, .sub 47 51 43, .add 52 52 47,
  .copy 51 43]
def fmStep : Prog := .seq fmA (.seq (pw 43 48) (.seq (opsP [.lt 48 51 43, .eqz 48 48])
  (.seq (.ite 48 fmB (opsP [.copy 48 48])) fmC)))
def FmW (i : Wd) : Prop := i = 43 ∨ i = 47 ∨ i = 48 ∨ i = 51 ∨ i = 52 ∨ Jk i
theorem finalMap_pow (c a p : ℕ) (hc : 1 ≤ c) :
    Net.finalMap (2 ^ c) (2 ^ a) p = if p < 2 ^ (c - 1) then p
      else if 2 ^ (c + a) - 2 ^ (c - 1) ≤ p then p + 2 ^ (c - 1) + 2 ^ (c - 1) - 2 ^ (c + a)
      else p + 2 ^ (c - 1) := by
  have h1 : 2 ^ c / 2 = 2 ^ (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ]; simp
  have h2 : 2 ^ a * 2 ^ c = 2 ^ (c + a) := by rw [← pow_add, add_comm]
  have h3 : 2 ^ c = 2 ^ (c - 1) + 2 ^ (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ]; simp; ring
  unfold Net.finalMap
  rw [h1, h2]
  split_ifs <;> omega
theorem frm_jk {D : Wd → Prop} (d : Wd) (hd : D d) (hj : ∀ i, Jk i → D i) {a b : St}
    (h : Frm (fun i => i = d ∨ Jk i) a b) : Frm D a b :=
  h.mono (fun i hi => hi.elim (fun e => e ▸ hd) (hj i))
theorem fmW_jk : ∀ i, Jk i → FmW i := fun i h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
theorem fmStep_fw {st : St} (hc4 : 4 ≤ st.w 49)
    (hcaW : st.w 49 + (st.w 49 - 2) / 2 < W)
    (hp : st.w 51 < 2 ^ (st.w 49 + (st.w 49 - 2) / 2))
    (hacc : st.w 52 + 2 ^ (st.w 49 + (st.w 49 - 2) / 2) ≤ 2 ^ W) (hC : Cx W st) :
    Fw x W S fmStep st (fun s =>
      s.w 51 = Net.finalMap (2 ^ st.w 49) (2 ^ ((st.w 49 - 2) / 2)) (st.w 51) % 2 ^ st.w 49 ∧
      s.w 52 = st.w 52 + (Net.finalMap (2 ^ st.w 49) (2 ^ ((st.w 49 - 2) / 2)) (st.w 51) -
        Net.finalMap (2 ^ st.w 49) (2 ^ ((st.w 49 - 2) / 2)) (st.w 51) % 2 ^ st.w 49) ∧
      Frm FmW st s) (60 * U W S) := by
  set c := st.w 49 with hcdef
  set a := (c - 2) / 2 with hadef
  set p := st.w 51 with hpdef
  set acc := st.w 52 with haccdef
  set f := Net.finalMap (2 ^ c) (2 ^ a) p with hfdef
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hcW : c < 2 ^ W := by
    have : c < W := by omega
    have := Nat.lt_two_pow_self (n := W); omega
  have hpc : 2 ^ (c - 1) ≤ 2 ^ (c + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMc : 2 ^ c = 2 ^ (c - 1) + 2 ^ (c - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [hd, pow_succ]; simp; ring
  have hcM : 2 ^ c ≤ 2 ^ (c + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsM : 2 * 2 ^ (c + a) ≤ 2 ^ W := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf_lt : f < 2 ^ (c + a) := by
    have := Net.finalMap_lt (2 ^ c) (2 ^ a) p (by positivity)
      (by rw [show 2 ^ a * 2 ^ c = 2 ^ (c + a) by rw [← pow_add, add_comm]]; exact hp)
    rwa [show 2 ^ a * 2 ^ c = 2 ^ (c + a) by rw [← pow_add, add_comm]] at this
  have hfv := finalMap_pow c a p (by omega)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W
      [.copy 47 49, .dec 47, .dec 47, .shr 47 47, .copy 48 49, .dec 48] st := ⟨_, rfl⟩
  have f1 : Frm FmW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, FmW]) st
  have a47 : s1.w 47 = a := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [dec2_mod (by omega) hcW]
  have a48 : s1.w 48 = c - 1 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [dec_mod (by omega) hcW]
  have a49 : s1.w 49 = c := f1.w 49 (by simp [FmW, Jk])
  have a51 : s1.w 51 = p := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a52 : s1.w 52 = acc := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have C1 : Cx W s1 := hC.frm (by simp [FmW, Jk]) f1
  refine fw_mono (c := 6 * opCost W S + (18 * opCost W S + (2 * opCost W S +
      ((24 * opCost W S + ctlCost + ctlCost) + 6 * opCost W S)))) ?_ (fun s h => h)
    (by simp only [U]; omega)
  unfold fmStep
  refine fw_seq (fw_ops [.copy 47 49, .dec 47, .dec 47, .shr 47 47, .copy 48 49, .dec 48] rfl
    (by simp) st) ?_
  rintro _ rfl; rw [← hs1]
  refine fw_seq (pw_c 43 48 (by simp [Jk]) (by decide) (by decide) (by omega) C1) ?_
  rintro s2 ⟨b43, hf2⟩
  have f2 : Frm FmW st s2 := f1.trans (frm_jk 43 (by simp [FmW]) fmW_jk hf2)
  have b47 : s2.w 47 = a := by rw [hf2.w 47 (by simp [Jk]), a47]
  have b49 : s2.w 49 = c := by rw [hf2.w 49 (by simp [Jk]), a49]
  have b51 : s2.w 51 = p := by rw [hf2.w 51 (by simp [Jk]), a51]
  have b52 : s2.w 52 = acc := by rw [hf2.w 52 (by simp [Jk]), a52]
  rw [a48] at b43
  have C2 : Cx W s2 := hC.frm (by simp [FmW, Jk]) f2
  refine fw_seq (fw_ops [.lt 48 51 43, .eqz 48 48] rfl (by simp) s2) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.lt 48 51 43, .eqz 48 48] s2 := ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm FmW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, FmW]) s2)
  have c48 : s3.w 48 % 2 = 1 ↔ 2 ^ (c - 1) ≤ p := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b51, b43]; by_cases h : p < 2 ^ (c - 1) <;> simp [h] <;> omega
  have c43 : s3.w 43 = 2 ^ (c - 1) := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b43
  have c47 : s3.w 47 = a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b47
  have c49 : s3.w 49 = c := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b49
  have c51 : s3.w 51 = p := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b51
  have c52 : s3.w 52 = acc := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b52
  have C3 : Cx W s3 := hC.frm (by simp [FmW, Jk]) f3
  have hB : Fw x W S (.ite 48 fmB (opsP [.copy 48 48])) s3
      (fun s => s.w 51 = f ∧ s.w 43 = 2 ^ (c - 1) ∧ s.w 52 = acc ∧ Frm FmW st s)
      (24 * opCost W S + ctlCost + ctlCost) := by
    refine fw_ite ?_ ?_
    · intro h1
      have hge := c48.mp h1
      unfold fmB
      refine fw_mono (c := opCost W S + (18 * opCost W S +
          (2 * opCost W S + (3 * opCost W S + ctlCost)))) ?_ (fun s h => h) (by omega)
      have hA := fw_ops (x := x) (W := W) (S := S) [.add 48 49 47] rfl (by simp) s3
      refine fw_seq (fw_mono hA (fun s h => h) (by simp)) ?_
      rintro _ rfl
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = applyAll x W [.add 48 49 47] s3 := ⟨_, rfl⟩
      rw [← hs4]
      have f4 : Frm FmW st s4 := f3.trans (by rw [hs4]; exact frm_ops _ _ (by simp [OkOp, FmW]) s3)
      have d48 : s4.w 48 = c + a := by
        rw [hs4]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [c49, c47, Nat.mod_eq_of_lt (by have := Nat.lt_two_pow_self (n := W); omega)]
      have d52 : s4.w 52 = acc := by rw [hs4]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact c52
      have C4 : Cx W s4 := hC.frm (by simp [FmW, Jk]) f4
      refine fw_seq (pw_c 47 48 (by simp [Jk]) (by decide) (by decide) (by omega) C4) ?_
      rintro s5 ⟨e47, hf5⟩
      rw [d48] at e47
      have f5 : Frm FmW st s5 := f4.trans (frm_jk 47 (by simp [FmW]) fmW_jk hf5)
      have e43 : s5.w 43 = 2 ^ (c - 1) := by
        rw [hf5.w 43 (by simp [Jk]), hs4]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact c43
      have e51 : s5.w 51 = p := by rw [hf5.w 51 (by simp [Jk]), hs4]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact c51
      have e52 : s5.w 52 = acc := by rw [hf5.w 52 (by simp [Jk]), d52]
      refine fw_seq (fw_ops [.sub 48 47 43, .lt 48 51 48] rfl (by simp) s5) ?_
      rintro _ rfl
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = applyAll x W [.sub 48 47 43, .lt 48 51 48] s5 := ⟨_, rfl⟩
      rw [← hs6]
      have f6 : Frm FmW st s6 := f5.trans (by rw [hs6]; exact frm_ops _ _ (by simp [OkOp, FmW]) s5)
      have g48 : s6.w 48 % 2 = 1 ↔ p < 2 ^ (c + a) - 2 ^ (c - 1) := by
        rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [e47, e43, e51, sub_mod_eq hpc (by omega)]
        by_cases h : p < 2 ^ (c + a) - 2 ^ (c - 1) <;> simp [h]
      have g43 : s6.w 43 = 2 ^ (c - 1) := by rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e43
      have g47 : s6.w 47 = 2 ^ (c + a) := by rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e47
      have g51 : s6.w 51 = p := by rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e51
      have g52 : s6.w 52 = acc := by rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e52
      refine fw_mono (fw_ite (c := 3 * opCost W S) ?_ ?_) (fun s h => h) le_rfl
      · intro h2
        have hlt := g48.mp h2
        refine fw_mono (fw_ops [.add 51 51 43] rfl (by simp) s6) ?_ (by simp; omega)
        rintro _ rfl
        refine ⟨?_, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g43, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g52,
          f6.trans (frm_ops _ _ (by simp [OkOp, FmW]) s6)⟩
        ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [g51, g43, Nat.mod_eq_of_lt (by omega), hfdef, hfv, if_neg (by omega), if_neg (by omega)]
      · intro h2
        have hge2 : 2 ^ (c + a) - 2 ^ (c - 1) ≤ p := by
          by_contra h'; have := g48.mpr (by omega); omega
        refine fw_mono (fw_ops [.add 51 51 43, .add 51 51 43, .sub 51 51 47] rfl (by simp) s6) ?_
          (by simp)
        rintro _ rfl
        refine ⟨?_, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g43, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g52,
          f6.trans (frm_ops _ _ (by simp [OkOp, FmW]) s6)⟩
        have q1 : (p + 2 ^ (c - 1)) % 2 ^ W = p + 2 ^ (c - 1) := Nat.mod_eq_of_lt (by omega)
        have q2 : (p + 2 ^ (c - 1) + 2 ^ (c - 1)) % 2 ^ W = p + 2 ^ (c - 1) + 2 ^ (c - 1) :=
          Nat.mod_eq_of_lt (by omega)
        ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
        rw [g51, g43, g47, q1, q2, sub_mod_eq (by omega) (by omega), hfdef, hfv, if_neg (by omega),
          if_pos hge2]
    · intro h0
      have hlt : p < 2 ^ (c - 1) := by
        by_contra h'; have := c48.mpr (by omega); omega
      refine fw_mono (fw_ops [.copy 48 48] rfl (by simp) s3) ?_ (by simp; omega)
      rintro _ rfl
      refine ⟨?_, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact c43, by ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact c52,
        f3.trans (frm_ops _ _ (by simp [OkOp, FmW]) s3)⟩
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [c51, hfdef, hfv, if_pos hlt]
  refine fw_seq hB ?_
  rintro s7 ⟨h51, h43, h52, hf7⟩
  have h49 : s7.w 49 = c := hf7.w 49 (by simp [FmW, Jk])
  refine fw_mono (fw_ops [.add 47 43 43, .dec 47, .band 43 51 47, .sub 47 51 43, .add 52 52 47,
    .copy 51 43] rfl (by simp) s7) ?_ (by simp)
  rintro _ rfl
  have hm : f % 2 ^ c ≤ f := Nat.mod_le _ _
  have hMW : 2 ^ c < 2 ^ W := by omega
  have hmask : f &&& (2 ^ c - 1) = f % 2 ^ c := Nat.and_two_pow_sub_one_eq_mod f c
  refine ⟨?_, ?_, hf7.trans (frm_ops _ _ (by simp [OkOp, FmW]) s7)⟩
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    rw [h43, h51, ← hMc, Nat.mod_eq_of_lt hMW, dec_mod (Nat.one_le_two_pow) hMW, hmask]
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    rw [h43, h51, h52, ← hMc, Nat.mod_eq_of_lt hMW, dec_mod (Nat.one_le_two_pow) hMW, hmask,
      sub_mod_eq hm (by omega), Nat.mod_eq_of_lt (by omega)]
def foutBody : Prog := .seq (opsP [.dec 50]) (.seq csProg (.seq fmStep (opsP [.nez 58 50])))
def foutProg : Prog := .seq (opsP [.zero 52, .nez 58 50])
  (.seq (.loop 58 foutBody) (opsP [.add 51 51 52]))
def FoW (i : Wd) : Prop := i = 43 ∨ (47 ≤ i.val ∧ i.val ≤ 52) ∨ i = 58 ∨ Jk i
theorem foW_jk : ∀ i, Jk i → FoW i := fun i h => Or.inr (Or.inr (Or.inr h))
theorem fout_step (c0 l p : ℕ) :
    Net.fout c0 (l + 1) p =
      (Net.finalMap (2 ^ Net.cs c0 l) (2 ^ ((Net.cs c0 l - 2) / 2)) p -
        Net.finalMap (2 ^ Net.cs c0 l) (2 ^ ((Net.cs c0 l - 2) / 2)) p % 2 ^ Net.cs c0 l) +
      Net.fout c0 l (Net.finalMap (2 ^ Net.cs c0 l) (2 ^ ((Net.cs c0 l - 2) / 2)) p %
        2 ^ Net.cs c0 l) := by
  rw [fout_succ]
  have := Nat.mod_add_div (Net.finalMap (2 ^ Net.cs c0 l) (2 ^ ((Net.cs c0 l - 2) / 2)) p)
    (2 ^ Net.cs c0 l)
  show _ / _ * _ + _ = _
  rw [show Net.as c0 l = (Net.cs c0 l - 2) / 2 from rfl]
  rw [Nat.mul_comm]; omega
theorem le_cs (c0 k : ℕ) (h : 4 ≤ c0) : k ≤ Net.cs c0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Net.cs_ge c0 k
    have e : Net.cs c0 (k + 1) = Net.cs c0 k + (Net.cs c0 k - 2) / 2 := rfl
    rw [e]; omega
theorem foutProg_fw {st : St} (h8 : 4 ≤ st.w 8) (hkk : Net.cs (st.w 8) (st.w 50) + 1 < W)
    (hp : st.w 51 < 2 ^ Net.cs (st.w 8) (st.w 50)) (hC : Cx W st) :
    Fw x W S foutProg st
      (fun s => s.w 51 = Net.fout (st.w 8) (st.w 50) (st.w 51) ∧ Frm FoW st s)
      ((st.w 50 + 2) * (st.w 50 + 2) * (70 * U W S)) := by
  set c0 := st.w 8 with hc0
  set kk := st.w 50 with hkkdef
  set p0 := st.w 51 with hp0
  set T := U W S with hT
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hopT : opCost W S ≤ T := by simp only [hT, U]; omega
  have hctT : ctlCost ≤ T := by simp only [hT, U]; omega
  have hWp : W < 2 ^ W := Nat.lt_two_pow_self
  have hcsK : 2 * 2 ^ Net.cs c0 kk ≤ 2 ^ W := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfK : Net.fout c0 kk p0 < 2 ^ Net.cs c0 kk := Net.fout_lt c0 kk p0 h8 hp
  have hkkW : kk < 2 ^ W := by
    have := le_cs c0 kk h8; omega
  let Inv : St → Prop := fun s => s.w 50 ≤ kk ∧ s.w 51 < 2 ^ Net.cs c0 (s.w 50) ∧
    s.w 52 + Net.fout c0 (s.w 50) (s.w 51) = Net.fout c0 kk p0 ∧
    s.w 58 = (if s.w 50 = 0 then 0 else 1) ∧ Frm FoW st s
  have hbody : ∀ s, Inv s → s.w 58 % 2 = 1 →
      Fw x W S foutBody s (fun s' => Inv s' ∧ s'.w 50 < s.w 50) ((kk + 2) * (70 * T)) := by
    rintro s ⟨h50, h51, h52, h58, hf⟩ hc
    have hl : s.w 50 ≠ 0 := by intro h; rw [h58, if_pos h] at hc; simp at hc
    obtain ⟨l, hl'⟩ : ∃ l, s.w 50 = l + 1 := ⟨s.w 50 - 1, by omega⟩
    have h8s : s.w 8 = c0 := hf.w 8 (by simp [FoW, Jk])
    have h20s : Cx W s := hC.frm (by simp [FoW, Jk]) hf
    have hcsl : Net.cs c0 (l + 1) ≤ Net.cs c0 kk := cs_mono c0 (by omega)
    have hcl : Net.cs c0 l ≤ Net.cs c0 (l + 1) := cs_mono c0 (by omega)
    have hsucc : Net.cs c0 (l + 1) = Net.cs c0 l + (Net.cs c0 l - 2) / 2 := rfl
    have hge := Net.cs_ge c0 l
    have hcost : opCost W S + ((l + 2) * (8 * T) + (60 * T + opCost W S)) ≤ (kk + 2) * (70 * T) := by
      have : (l + 2) * (8 * T) ≤ (kk + 2) * (8 * T) := Nat.mul_le_mul_right _ (by omega)
      have : (kk + 2) * (70 * T) = (kk + 2) * (8 * T) + (kk + 2) * (62 * T) := by ring
      have : 62 * T ≤ (kk + 2) * (62 * T) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine fw_mono (c := opCost W S + ((l + 2) * (8 * T) + (60 * T + opCost W S))) ?_
      (fun s h => h) hcost
    unfold foutBody
    refine fw_seq (fw_mono (fw_ops [.dec 50] rfl (by simp) s) (fun s h => h) (by simp)) ?_
    rintro _ rfl
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.dec 50] s := ⟨_, rfl⟩
    rw [← hs1]
    have f1 : Frm FoW s s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, FoW]) s
    have a50 : s1.w 50 = l := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [hl', dec_mod (by omega) (by omega)]; rfl
    have a8 : s1.w 8 = c0 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h8s
    have a51 : s1.w 51 = s.w 51 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    have a52 : s1.w 52 = s.w 52 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    have C1 : Cx W s1 := h20s.frm (by simp [FoW, Jk]) f1
    have hcs := csProg_fw (x := x) (S := S) (st := s1) (by rw [a8]; omega)
      (lt_of_le_of_lt (show s1.w 50 ≤ kk by rw [a50]; omega) hkkW)
      (by rw [a8, a50]; omega)
    rw [a8, a50] at hcs
    refine fw_seq hcs ?_
    rintro s2 ⟨b49, hf2⟩
    have f2 : Frm FoW s s2 := f1.trans (hf2.mono (fun i hi => by
      rcases hi with h | h | h | h <;> simp [FoW, h]))
    have b51 : s2.w 51 = s.w 51 := by rw [hf2.w 51 (by simp [CsW]), a51]
    have b52 : s2.w 52 = s.w 52 := by rw [hf2.w 52 (by simp [CsW]), a52]
    have b50 : s2.w 50 = l := by rw [hf2.w 50 (by simp [CsW]), a50]
    have C2 : Cx W s2 := h20s.frm (by simp [FoW, Jk]) f2
    have hacc : s.w 52 ≤ Net.fout c0 kk p0 := by omega
    have hfm := fmStep_fw (x := x) (S := S) (st := s2) (by rw [b49]; omega)
      (by rw [b49, ← hsucc]; omega) (by rw [b49, ← hsucc, b51, ← hl']; exact h51)
      (by
        rw [b49, ← hsucc, b52]
        have : 2 ^ Net.cs c0 (l + 1) ≤ 2 ^ Net.cs c0 kk := Nat.pow_le_pow_right (by norm_num) hcsl
        omega) C2
    rw [b49, b51, b52] at hfm
    refine fw_seq hfm ?_
    rintro s3 ⟨c51, c52, hf3⟩
    have f3 : Frm FoW s s3 := f2.trans (hf3.mono (fun i hi => by
      rcases hi with h | h | h | h | h | h <;> simp [FoW, h]))
    have c50 : s3.w 50 = l := by rw [hf3.w 50 (by simp [FmW, Jk]), b50]
    refine fw_mono (fw_ops [.nez 58 50] rfl (by simp) s3) ?_ (by simp)
    rintro _ rfl
    have hstep := fout_step c0 l (s.w 51)
    have hmlt : Net.finalMap (2 ^ Net.cs c0 l) (2 ^ ((Net.cs c0 l - 2) / 2)) (s.w 51) %
        2 ^ Net.cs c0 l < 2 ^ Net.cs c0 l := Nat.mod_lt _ (by positivity)
    refine ⟨⟨?_, ?_, ?_, ?_, hf.trans (f3.trans (frm_ops _ _ (by simp [OkOp, FoW]) s3))⟩, ?_⟩
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); omega
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [c50, c51]; exact hmlt
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [c50, c51, c52, ← h52, hl', hstep]; ring
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); omega
  have e0 : ∀ i, (applyAll x W [.zero 52, .nez 58 50] st).w i =
      if i = 58 then (if kk = 0 then 0 else 1) else if i = 52 then 0 else st.w i := by
    intro i; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have hI0 : Inv (applyAll x W [.zero 52, .nez 58 50] st) := by
    refine ⟨?_, ?_, ?_, ?_, frm_ops _ _ (by simp [OkOp, FoW]) st⟩
    · rw [e0]; simp; exact le_rfl
    · rw [e0, e0]; simpa using hp
    · rw [e0, e0, e0]; simp; rfl
    · rw [e0, e0]; simp; rfl
  have hloop := fw_loop (x := x) (S := S) (k := 58) Inv (fun s => s.w 50) ((kk + 2) * (70 * T))
    hI0 hbody
  have e50 : (applyAll x W [.zero 52, .nez 58 50] st).w 50 = kk := by rw [e0]; simp; rfl
  rw [e50] at hloop
  unfold foutProg
  have htot : 2 * opCost W S + ((kk + 1) * ((kk + 2) * (70 * T) + ctlCost) + opCost W S) ≤
      (kk + 2) * (kk + 2) * (70 * T) := by
    have h1 : (kk + 1) * ((kk + 2) * (70 * T) + ctlCost) ≤ (kk + 1) * ((kk + 2) * (70 * T) + T) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (kk + 2) * (kk + 2) * (70 * T) = (kk + 1) * ((kk + 2) * (70 * T) + T) +
      ((kk + 2) * (70 * T) - (kk + 1) * T) := by
      have : (kk + 1) * T ≤ (kk + 2) * (70 * T) := by nlinarith
      zify [this]; push_cast; ring
    have h3 : 3 * T ≤ (kk + 2) * (70 * T) - (kk + 1) * T := by
      have : (kk + 1) * T + 3 * T ≤ (kk + 2) * (70 * T) := by nlinarith
      omega
    omega
  refine fw_mono (Q := fun s => s.w 51 = Net.fout c0 kk p0 ∧ Frm FoW st s)
    (fw_seq (fw_ops [.zero 52, .nez 58 50] rfl (by simp) st) (fun s h => ?_)) (fun s h => h)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [h]
  refine fw_seq hloop ?_
  rintro s4 ⟨⟨h50, h51, h52, h58, hf⟩, hc⟩
  have : s4.w 50 = 0 := by
    by_contra h'; rw [h58, if_neg h'] at hc; simp at hc
  refine fw_mono (fw_ops [.add 51 51 52] rfl (by simp) s4) ?_ (by simp)
  rintro _ rfl
  refine ⟨?_, hf.trans (frm_ops _ _ (by simp [OkOp, FoW]) s4)⟩
  rw [this] at h52 h51
  have hf0 : Net.fout c0 0 (s4.w 51) = s4.w 51 := rfl
  rw [hf0] at h52
  ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [Nat.mod_eq_of_lt (by omega)]; omega
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def PhW (i : Wd) : Prop :=
  i = 43 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 51 ∨ i = 58 ∨ Jk i
theorem phW_jk : ∀ i, Jk i → PhW i := fun i h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr h)))))
def ph1 : Prog :=
  .seq (opsP [.sub 48 56 50]) (.seq (pw 47 56) (.seq (opsP [.dec 47, .band 43 49 47])
  (.seq (shR 47 43 48) (.seq (shL 47 47 56) (.seq (pw 51 48) (.seq (opsP [.dec 51, .band 51 43 51])
  (.seq (shL 51 51 50) (.seq (shR 58 49 56) (opsP [.add 49 47 51, .add 49 49 58])))))))))
theorem two_pow_lt {k W : ℕ} (h : k < W) : 2 ^ k < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) h
theorem mask_eq (r k W : ℕ) (hk : k < W) :
    r &&& ((2 ^ k + (2 ^ W - 1)) % 2 ^ W) = r % 2 ^ k := by
  rw [dec_mod Nat.one_le_two_pow (two_pow_lt hk), Nat.and_two_pow_sub_one_eq_mod]
theorem ph1_fw {st : St} (hac : st.w 50 ≤ st.w 56) (hW : st.w 56 + st.w 50 < W)
    (hr : st.w 49 < 2 ^ (st.w 56 + st.w 50)) (hC : Cx W st) :
    Fw x W S ph1 st (fun s => s.w 49 = Net.phaseMap (2 ^ st.w 56) (2 ^ st.w 50) 1 (st.w 49) ∧
      Frm PhW st s) (110 * opCost W S) := by
  set c := st.w 56 with hc
  set a := st.w 50 with ha
  set r := st.w 49 with hrdef
  have hcW : c < 2 ^ W := lt_trans (by omega) (Nat.lt_two_pow_self)
  have hpc : 2 ^ c < 2 ^ W := two_pow_lt (by omega)
  have hca : 2 ^ c = 2 ^ (c - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have hcaW : 2 ^ (c + a) < 2 ^ W := two_pow_lt hW
  have hcaE : 2 ^ (c + a) = 2 ^ c * 2 ^ a := pow_add 2 c a
  have hrM : r % 2 ^ c < 2 ^ c := Nat.mod_lt _ (by positivity)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.sub 48 56 50] st := ⟨_, rfl⟩
  have f1 : Frm PhW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, PhW]) st
  have a48 : s1.w 48 = c - a := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact sub_mod_eq hac hcW
  have a56 : s1.w 56 = c := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a49 : s1.w 49 = r := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a50 : s1.w 50 = a := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have C1 : Cx W s1 := hC.frm (by simp [PhW, Jk]) f1
  refine fw_mono (c := opCost W S + (18 * opCost W S + (2 * opCost W S + (16 * opCost W S +
    (16 * opCost W S + (18 * opCost W S + (2 * opCost W S + (16 * opCost W S +
    (16 * opCost W S + 2 * opCost W S))))))))) ?_ (fun s h => h) (by omega)
  unfold ph1
  refine fw_seq (fw_mono (fw_ops [.sub 48 56 50] rfl (by simp) st) (fun s h => h) (by simp)) ?_
  rintro _ rfl; rw [← hs1]
  refine fw_seq (pw_c 47 56 (by simp [Jk]) (by decide) (by decide) (by omega) C1) ?_
  rintro s2 ⟨b47, h2⟩
  have f2 : Frm PhW st s2 := f1.trans (frm_jk 47 (by simp [PhW]) phW_jk h2)
  rw [a56] at b47
  have b48 : s2.w 48 = c - a := by rw [h2.w 48 (by simp [Jk]), a48]
  have b49 : s2.w 49 = r := by rw [h2.w 49 (by simp [Jk]), a49]
  have b50 : s2.w 50 = a := by rw [h2.w 50 (by simp [Jk]), a50]
  have b56 : s2.w 56 = c := by rw [h2.w 56 (by simp [Jk]), a56]
  refine fw_seq (fw_ops [.dec 47, .band 43 49 47] rfl (by simp) s2) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.dec 47, .band 43 49 47] s2 := ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm PhW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, PhW]) s2)
  have c43 : s3.w 43 = r % 2 ^ c := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b49, b47, mask_eq r c W (by omega)]
  have c48 : s3.w 48 = c - a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b48
  have c49 : s3.w 49 = r := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b49
  have c50 : s3.w 50 = a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b50
  have c56 : s3.w 56 = c := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b56
  have C3 : Cx W s3 := hC.frm (by simp [PhW, Jk]) f3
  refine fw_seq (shR_c 47 43 48 (by simp [Jk]) (by rw [c43]; omega) (by rw [c48]; omega) C3) ?_
  rintro s4 ⟨d47, h4⟩
  rw [c43, c48] at d47
  have f4 : Frm PhW st s4 := f3.trans (frm_jk 47 (by simp [PhW]) phW_jk h4)
  have d43 : s4.w 43 = r % 2 ^ c := by rw [h4.w 43 (by simp [Jk]), c43]
  have d48 : s4.w 48 = c - a := by rw [h4.w 48 (by simp [Jk]), c48]
  have d49 : s4.w 49 = r := by rw [h4.w 49 (by simp [Jk]), c49]
  have d50 : s4.w 50 = a := by rw [h4.w 50 (by simp [Jk]), c50]
  have d56 : s4.w 56 = c := by rw [h4.w 56 (by simp [Jk]), c56]
  have C4 : Cx W s4 := hC.frm (by simp [PhW, Jk]) f4
  have hq : r % 2 ^ c / 2 ^ (c - a) < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hca]; exact hrM
  have hqM : r % 2 ^ c / 2 ^ (c - a) * 2 ^ c < 2 ^ W := by
    have : r % 2 ^ c / 2 ^ (c - a) * 2 ^ c < 2 ^ a * 2 ^ c := Nat.mul_lt_mul_of_pos_right hq (by positivity)
    rw [mul_comm (2 ^ a), ← hcaE] at this; omega
  refine fw_seq (shL_c 47 47 56 (by simp [Jk]) (by rw [d47, d56]; exact hqM) (by rw [d56]; omega)
    C4) ?_
  rintro s5 ⟨e47, h5⟩
  rw [d47, d56] at e47
  have f5 : Frm PhW st s5 := f4.trans (frm_jk 47 (by simp [PhW]) phW_jk h5)
  have e43 : s5.w 43 = r % 2 ^ c := by rw [h5.w 43 (by simp [Jk]), d43]
  have e48 : s5.w 48 = c - a := by rw [h5.w 48 (by simp [Jk]), d48]
  have e49 : s5.w 49 = r := by rw [h5.w 49 (by simp [Jk]), d49]
  have e50 : s5.w 50 = a := by rw [h5.w 50 (by simp [Jk]), d50]
  have e56 : s5.w 56 = c := by rw [h5.w 56 (by simp [Jk]), d56]
  have C5 : Cx W s5 := hC.frm (by simp [PhW, Jk]) f5
  refine fw_seq (pw_c 51 48 (by simp [Jk]) (by decide) (by decide) (by rw [e48]; omega) C5) ?_
  rintro s6 ⟨g51, h6⟩
  rw [e48] at g51
  have f6 : Frm PhW st s6 := f5.trans (frm_jk 51 (by simp [PhW]) phW_jk h6)
  have g43 : s6.w 43 = r % 2 ^ c := by rw [h6.w 43 (by simp [Jk]), e43]
  have g47 : s6.w 47 = r % 2 ^ c / 2 ^ (c - a) * 2 ^ c := by rw [h6.w 47 (by simp [Jk]), e47]
  have g49 : s6.w 49 = r := by rw [h6.w 49 (by simp [Jk]), e49]
  have g50 : s6.w 50 = a := by rw [h6.w 50 (by simp [Jk]), e50]
  have g56 : s6.w 56 = c := by rw [h6.w 56 (by simp [Jk]), e56]
  refine fw_seq (fw_ops [.dec 51, .band 51 43 51] rfl (by simp) s6) ?_
  rintro _ rfl
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = applyAll x W [.dec 51, .band 51 43 51] s6 := ⟨_, rfl⟩
  rw [← hs7]
  have f7 : Frm PhW st s7 := f6.trans (by rw [hs7]; exact frm_ops _ _ (by simp [OkOp, PhW]) s6)
  have k51 : s7.w 51 = r % 2 ^ c % 2 ^ (c - a) := by
    rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [g43, g51, mask_eq _ (c - a) W (by omega)]
  have k47 : s7.w 47 = r % 2 ^ c / 2 ^ (c - a) * 2 ^ c := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g47
  have k49 : s7.w 49 = r := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g49
  have k50 : s7.w 50 = a := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g50
  have k56 : s7.w 56 = c := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g56
  have C7 : Cx W s7 := hC.frm (by simp [PhW, Jk]) f7
  have hv : r % 2 ^ c % 2 ^ (c - a) * 2 ^ a < 2 ^ c := by
    rw [hca]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  refine fw_seq (shL_c 51 51 50 (by simp [Jk]) (by rw [k51, k50]; omega) (by rw [k50]; omega) C7) ?_
  rintro s8 ⟨l51, h8⟩
  rw [k51, k50] at l51
  have f8 : Frm PhW st s8 := f7.trans (frm_jk 51 (by simp [PhW]) phW_jk h8)
  have l47 : s8.w 47 = r % 2 ^ c / 2 ^ (c - a) * 2 ^ c := by rw [h8.w 47 (by simp [Jk]), k47]
  have l49 : s8.w 49 = r := by rw [h8.w 49 (by simp [Jk]), k49]
  have l56 : s8.w 56 = c := by rw [h8.w 56 (by simp [Jk]), k56]
  have C8 : Cx W s8 := hC.frm (by simp [PhW, Jk]) f8
  refine fw_seq (shR_c 58 49 56 (by simp [Jk]) (by rw [l49]; omega) (by rw [l56]; omega) C8) ?_
  rintro s9 ⟨m58, h9⟩
  rw [l49, l56] at m58
  have f9 : Frm PhW st s9 := f8.trans (frm_jk 58 (by simp [PhW]) phW_jk h9)
  have m47 : s9.w 47 = r % 2 ^ c / 2 ^ (c - a) * 2 ^ c := by rw [h9.w 47 (by simp [Jk]), l47]
  have m51 : s9.w 51 = r % 2 ^ c % 2 ^ (c - a) * 2 ^ a := by rw [h9.w 51 (by simp [Jk]), l51]
  refine fw_mono (fw_ops [.add 49 47 51, .add 49 49 58] rfl (by simp) s9) ?_ (by simp)
  rintro _ rfl
  refine ⟨?_, f9.trans (frm_ops _ _ (by simp [OkOp, PhW]) s9)⟩
  have hdiv : 2 ^ c / 2 ^ a = 2 ^ (c - a) := Nat.pow_div hac (by norm_num)
  have hrq : r / 2 ^ c < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hcaE]; exact hr
  have hsum : r % 2 ^ c / 2 ^ (c - a) * 2 ^ c + r % 2 ^ c % 2 ^ (c - a) * 2 ^ a + r / 2 ^ c <
      2 ^ W := by
    have := Net.phaseMap_lt (2 ^ c) (2 ^ a) 1 r (by positivity)
      (by rw [hdiv, ← hca]) (by rw [mul_comm, ← hcaE]; exact hr)
    unfold Net.phaseMap at this
    simp only [one_ne_zero, if_false, if_true, hdiv] at this
    rw [mul_comm (2 ^ a), ← hcaE] at this
    omega
  have q1 : (r % 2 ^ c / 2 ^ (c - a) * 2 ^ c + r % 2 ^ c % 2 ^ (c - a) * 2 ^ a) % 2 ^ W =
      r % 2 ^ c / 2 ^ (c - a) * 2 ^ c + r % 2 ^ c % 2 ^ (c - a) * 2 ^ a := Nat.mod_eq_of_lt (by omega)
  ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
  rw [m47, m51, m58, q1, Nat.mod_eq_of_lt hsum]
  unfold Net.phaseMap
  simp only [one_ne_zero, if_false, if_true, hdiv]
def ph2 : Prog := .seq (pw 47 50) (.seq (opsP [.dec 47, .band 47 49 47]) (.seq (shL 47 47 56)
  (.seq (shR 51 49 50) (opsP [.add 49 47 51]))))
theorem ph2_fw {st : St} (hac : st.w 50 ≤ st.w 56) (hW : st.w 56 + st.w 50 < W)
    (hr : st.w 49 < 2 ^ (st.w 56 + st.w 50)) (hC : Cx W st) :
    Fw x W S ph2 st (fun s => s.w 49 = Net.phaseMap (2 ^ st.w 56) (2 ^ st.w 50) 2 (st.w 49) ∧
      Frm PhW st s) (110 * opCost W S) := by
  set c := st.w 56 with hc
  set a := st.w 50 with ha
  set r := st.w 49 with hrdef
  have hcaW : 2 ^ (c + a) < 2 ^ W := two_pow_lt hW
  have hcaE : 2 ^ (c + a) = 2 ^ c * 2 ^ a := pow_add 2 c a
  refine fw_mono (c := 18 * opCost W S + (2 * opCost W S + (16 * opCost W S + (16 * opCost W S +
    opCost W S)))) ?_ (fun s h => h) (by omega)
  unfold ph2
  refine fw_seq (pw_c 47 50 (by simp [Jk]) (by decide) (by decide) (by omega) hC) ?_
  rintro s2 ⟨b47, h2⟩
  have f2 : Frm PhW st s2 := frm_jk 47 (by simp [PhW]) phW_jk h2
  have b49 : s2.w 49 = r := h2.w 49 (by simp [Jk])
  have b50 : s2.w 50 = a := h2.w 50 (by simp [Jk])
  have b56 : s2.w 56 = c := h2.w 56 (by simp [Jk])
  refine fw_seq (fw_ops [.dec 47, .band 47 49 47] rfl (by simp) s2) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.dec 47, .band 47 49 47] s2 := ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm PhW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, PhW]) s2)
  have c47 : s3.w 47 = r % 2 ^ a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b49, b47, mask_eq r a W (by omega)]
  have c49 : s3.w 49 = r := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b49
  have c50 : s3.w 50 = a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b50
  have c56 : s3.w 56 = c := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b56
  have C3 : Cx W s3 := hC.frm (by simp [PhW, Jk]) f3
  have hA : r % 2 ^ a * 2 ^ c < 2 ^ (c + a) := by
    rw [hcaE, mul_comm (2 ^ c)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  refine fw_seq (shL_c 47 47 56 (by simp [Jk]) (by rw [c47, c56]; omega) (by rw [c56]; omega) C3) ?_
  rintro s4 ⟨d47, h4⟩
  rw [c47, c56] at d47
  have f4 : Frm PhW st s4 := f3.trans (frm_jk 47 (by simp [PhW]) phW_jk h4)
  have d49 : s4.w 49 = r := by rw [h4.w 49 (by simp [Jk]), c49]
  have d50 : s4.w 50 = a := by rw [h4.w 50 (by simp [Jk]), c50]
  have C4 : Cx W s4 := hC.frm (by simp [PhW, Jk]) f4
  refine fw_seq (shR_c 51 49 50 (by simp [Jk]) (by rw [d49]; omega) (by rw [d50]; omega) C4) ?_
  rintro s5 ⟨e51, h5⟩
  rw [d49, d50] at e51
  have f5 : Frm PhW st s5 := f4.trans (frm_jk 51 (by simp [PhW]) phW_jk h5)
  have e47 : s5.w 47 = r % 2 ^ a * 2 ^ c := by rw [h5.w 47 (by simp [Jk]), d47]
  refine fw_mono (fw_ops [.add 49 47 51] rfl (by simp) s5) ?_ (by simp)
  rintro _ rfl
  refine ⟨?_, f5.trans (frm_ops _ _ (by simp [OkOp, PhW]) s5)⟩
  have hlt := Net.phaseMap_lt (2 ^ c) (2 ^ a) 2 r (by positivity)
    (by rw [Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hac)]) (by rw [mul_comm, ← hcaE]; exact hr)
  unfold Net.phaseMap at hlt ⊢
  simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_false] at hlt ⊢
  ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
  have hsc : 2 ^ a * 2 ^ c = 2 ^ (c + a) := by rw [hcaE, mul_comm]
  rw [hsc] at hlt
  simp only [if_true] at hlt; rw [e47, e51, Nat.mod_eq_of_lt (by omega)]
def ph3 : Prog := .seq (opsP [.copy 48 56, .dec 48]) (.seq (pw 47 48) (.seq (opsP [.lt 43 49 47])
  (.ite 43 (opsP [.copy 43 43]) (.seq (pw 51 56) (.seq (opsP [.lt 43 49 51])
    (.ite 43 (.seq (opsP [.add 48 56 50]) (.seq (pw 58 48) (opsP [.sub 58 58 51, .add 49 49 58])))
      (opsP [.sub 49 49 47])))))))
theorem ph3_fw {st : St} (hc1 : 1 ≤ st.w 56) (hW : st.w 56 + st.w 50 < W)
    (hr : st.w 49 < 2 ^ (st.w 56 + st.w 50)) (hC : Cx W st) :
    Fw x W S ph3 st (fun s => s.w 49 = Net.phaseMap (2 ^ st.w 56) (2 ^ st.w 50) 3 (st.w 49) ∧
      Frm PhW st s) (110 * U W S) := by
  set c := st.w 56 with hc
  set a := st.w 50 with ha
  set r := st.w 49 with hrdef
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hcaW : 2 ^ (c + a) < 2 ^ W := two_pow_lt hW
  have hcaE : 2 ^ (c + a) = 2 ^ c * 2 ^ a := pow_add 2 c a
  have hMc : 2 ^ c = 2 ^ (c - 1) + 2 ^ (c - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [hd, pow_succ]; simp; ring
  have hcM : 2 ^ c ≤ 2 ^ (c + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hval : Net.phaseMap (2 ^ c) (2 ^ a) 3 r = if r < 2 ^ (c - 1) then r
      else if r < 2 ^ c then 2 ^ (c + a) - 2 ^ c + r else r - 2 ^ (c - 1) := by
    unfold Net.phaseMap
    have h2 : 2 ^ c / 2 = 2 ^ (c - 1) := by omega
    simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, if_false, h2, hcaE, mul_comm (2 ^ a)]
  refine fw_mono (c := 2 * opCost W S + (18 * opCost W S + (opCost W S +
    ((18 * opCost W S + (opCost W S + ((opCost W S + (18 * opCost W S + 2 * opCost W S)) +
      ctlCost))) + ctlCost)))) ?_ (fun s h => h) (by simp only [U]; omega)
  unfold ph3
  refine fw_seq (fw_ops [.copy 48 56, .dec 48] rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.copy 48 56, .dec 48] st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm PhW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, PhW]) st
  have a48 : s1.w 48 = c - 1 := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact dec_mod hc1 (lt_trans (by omega) Nat.lt_two_pow_self)
  have a49 : s1.w 49 = r := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a50 : s1.w 50 = a := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a56 : s1.w 56 = c := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have C1 : Cx W s1 := hC.frm (by simp [PhW, Jk]) f1
  refine fw_seq (pw_c 47 48 (by simp [Jk]) (by decide) (by decide) (by rw [a48]; omega) C1) ?_
  rintro s2 ⟨b47, h2⟩
  rw [a48] at b47
  have f2 : Frm PhW st s2 := f1.trans (frm_jk 47 (by simp [PhW]) phW_jk h2)
  have b49 : s2.w 49 = r := by rw [h2.w 49 (by simp [Jk]), a49]
  have b50 : s2.w 50 = a := by rw [h2.w 50 (by simp [Jk]), a50]
  have b56 : s2.w 56 = c := by rw [h2.w 56 (by simp [Jk]), a56]
  refine fw_seq (fw_mono (fw_ops [.lt 43 49 47] rfl (by simp) s2) (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.lt 43 49 47] s2 := ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm PhW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, PhW]) s2)
  have c43 : s3.w 43 % 2 = 1 ↔ r < 2 ^ (c - 1) := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b49, b47]; by_cases h : r < 2 ^ (c - 1) <;> simp [h]
  have c47 : s3.w 47 = 2 ^ (c - 1) := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b47
  have c49 : s3.w 49 = r := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b49
  have c50 : s3.w 50 = a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b50
  have c56 : s3.w 56 = c := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b56
  have C3 : Cx W s3 := hC.frm (by simp [PhW, Jk]) f3
  refine fw_ite ?_ ?_
  · intro h1
    have hlt := c43.mp h1
    refine fw_mono (fw_ops [.copy 43 43] rfl (by simp) s3) ?_ (by simp; omega)
    rintro _ rfl
    refine ⟨?_, f3.trans (frm_ops _ _ (by simp [OkOp, PhW]) s3)⟩
    ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [c49, hval, if_pos hlt]
  · intro h0
    have hge : 2 ^ (c - 1) ≤ r := by
      by_contra h; have := c43.mpr (by omega); omega
    refine fw_seq (pw_c 51 56 (by simp [Jk]) (by decide) (by decide) (by rw [c56]; omega) C3) ?_
    rintro s4 ⟨d51, h4⟩
    rw [c56] at d51
    have f4 : Frm PhW st s4 := f3.trans (frm_jk 51 (by simp [PhW]) phW_jk h4)
    have d47 : s4.w 47 = 2 ^ (c - 1) := by rw [h4.w 47 (by simp [Jk]), c47]
    have d49 : s4.w 49 = r := by rw [h4.w 49 (by simp [Jk]), c49]
    have d50 : s4.w 50 = a := by rw [h4.w 50 (by simp [Jk]), c50]
    have d56 : s4.w 56 = c := by rw [h4.w 56 (by simp [Jk]), c56]
    refine fw_seq (fw_mono (fw_ops [.lt 43 49 51] rfl (by simp) s4) (fun s h => h) (by simp)) ?_
    rintro _ rfl
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = applyAll x W [.lt 43 49 51] s4 := ⟨_, rfl⟩
    rw [← hs5]
    have f5 : Frm PhW st s5 := f4.trans (by rw [hs5]; exact frm_ops _ _ (by simp [OkOp, PhW]) s4)
    have e43 : s5.w 43 % 2 = 1 ↔ r < 2 ^ c := by
      rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [d49, d51]; by_cases h : r < 2 ^ c <;> simp [h]
    have e47 : s5.w 47 = 2 ^ (c - 1) := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d47
    have e49 : s5.w 49 = r := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d49
    have e50 : s5.w 50 = a := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d50
    have e51 : s5.w 51 = 2 ^ c := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d51
    have e56 : s5.w 56 = c := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d56
    have C5 : Cx W s5 := hC.frm (by simp [PhW, Jk]) f5
    refine fw_ite ?_ ?_
    · intro h1
      have hlt := e43.mp h1
      refine fw_seq (fw_mono (fw_ops [.add 48 56 50] rfl (by simp) s5) (fun s h => h) (by simp)) ?_
      rintro _ rfl
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = applyAll x W [.add 48 56 50] s5 := ⟨_, rfl⟩
      rw [← hs6]
      have f6 : Frm PhW st s6 := f5.trans (by rw [hs6]; exact frm_ops _ _ (by simp [OkOp, PhW]) s5)
      have g48 : s6.w 48 = c + a := by
        rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [e56, e50, Nat.mod_eq_of_lt (lt_trans (by omega) Nat.lt_two_pow_self)]
      have g49 : s6.w 49 = r := by rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e49
      have g51 : s6.w 51 = 2 ^ c := by rw [hs6]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact e51
      have C6 : Cx W s6 := hC.frm (by simp [PhW, Jk]) f6
      refine fw_seq (pw_c 58 48 (by simp [Jk]) (by decide) (by decide) (by rw [g48]; omega) C6) ?_
      rintro s7 ⟨k58, h7⟩
      rw [g48] at k58
      have f7 : Frm PhW st s7 := f6.trans (frm_jk 58 (by simp [PhW]) phW_jk h7)
      have k49 : s7.w 49 = r := by rw [h7.w 49 (by simp [Jk]), g49]
      have k51 : s7.w 51 = 2 ^ c := by rw [h7.w 51 (by simp [Jk]), g51]
      refine fw_mono (fw_ops [.sub 58 58 51, .add 49 49 58] rfl (by simp) s7) ?_ (by simp)
      rintro _ rfl
      refine ⟨?_, f7.trans (frm_ops _ _ (by simp [OkOp, PhW]) s7)⟩
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      rw [k58, k51, k49, sub_mod_eq hcM hcaW, Nat.mod_eq_of_lt (by omega), hval, if_neg (by omega),
        if_pos hlt]
      ring
    · intro h0'
      have hge' : 2 ^ c ≤ r := by
        by_contra h; have := e43.mpr (by omega); omega
      refine fw_mono (fw_ops [.sub 49 49 47] rfl (by simp) s5) ?_ (by simp)
      rintro _ rfl
      refine ⟨?_, f5.trans (frm_ops _ _ (by simp [OkOp, PhW]) s5)⟩
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      rw [e49, e47, sub_mod_eq (by omega) (by omega), hval, if_neg (by omega), if_neg (by omega)]
def phaseProg : Prog := .seq (opsP [.copy 43 53, .dec 43, .eqz 43 43])
  (.ite 43 ph1 (.seq (opsP [.copy 43 53, .dec 43, .dec 43, .eqz 43 43]) (.ite 43 ph2 ph3)))
theorem phaseProg_fw {st : St} (hφ1 : 1 ≤ st.w 53) (hφ3 : st.w 53 ≤ 3) (hac : st.w 50 ≤ st.w 56)
    (hc1 : 1 ≤ st.w 56) (hW : st.w 56 + st.w 50 < W)
    (hr : st.w 49 < 2 ^ (st.w 56 + st.w 50)) (hC : Cx W st) :
    Fw x W S phaseProg st (fun s =>
      s.w 49 = Net.phaseMap (2 ^ st.w 56) (2 ^ st.w 50) (st.w 53) (st.w 49) ∧ Frm PhW st s)
      (130 * U W S) := by
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have h3W : 3 < 2 ^ W := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine fw_mono (c := 3 * opCost W S + ((4 * opCost W S + (110 * U W S + ctlCost)) + ctlCost)) ?_
    (fun s h => h) (by simp only [U]; omega)
  unfold phaseProg
  refine fw_seq (fw_ops [.copy 43 53, .dec 43, .eqz 43 43] rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.copy 43 53, .dec 43, .eqz 43 43] st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm PhW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, PhW]) st
  have q : ∀ i : Wd, i ≠ 43 → s1.w i = st.w i := by intro i hi; rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [hi]
  have C1 : Cx W s1 := hC.frm (by simp [PhW, Jk]) f1
  have c43 : s1.w 43 % 2 = 1 ↔ st.w 53 = 1 := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [dec_mod hφ1 (by omega)]
    by_cases h : st.w 53 - 1 = 0
    · rw [if_pos h]; constructor <;> intro <;> omega
    · rw [if_neg h]; constructor <;> intro <;> omega
  have e49 := q 49 (by decide); have e50 := q 50 (by decide); have e56 := q 56 (by decide)
  refine fw_ite ?_ ?_
  · intro h1
    have hφ := c43.mp h1
    refine fw_mono (ph1_fw (x := x) (S := S) (st := s1) (by rw [e50, e56]; exact hac)
      (by rw [e50, e56]; exact hW) (by rw [e49, e50, e56]; exact hr) C1) ?_ (by simp only [U]; omega)
    rintro s ⟨h49, hf⟩
    refine ⟨by rw [h49, e49, e50, e56, hφ], f1.trans hf⟩
  · intro h0
    have hφ : st.w 53 ≠ 1 := fun h => by have := c43.mpr h; omega
    refine fw_seq (fw_ops [.copy 43 53, .dec 43, .dec 43, .eqz 43 43] rfl (by simp) s1) ?_
    rintro _ rfl
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = applyAll x W [.copy 43 53, .dec 43, .dec 43, .eqz 43 43] s1 :=
      ⟨_, rfl⟩
    rw [← hs2]
    have f2 : Frm PhW st s2 := f1.trans (by rw [hs2]; exact frm_ops _ _ (by simp [OkOp, PhW]) s1)
    have q2 : ∀ i : Wd, i ≠ 43 → s2.w i = st.w i := by
      intro i hi; rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [hi]; exact q i hi
    have C2 : Cx W s2 := hC.frm (by simp [PhW, Jk]) f2
    have c43' : s2.w 43 % 2 = 1 ↔ st.w 53 = 2 := by
      rw [hs2]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [q 53 (by decide), dec2_mod (by omega) (by omega)]
      by_cases h : st.w 53 - 2 = 0
      · rw [if_pos h]; constructor <;> intro <;> omega
      · rw [if_neg h]; constructor <;> intro <;> omega
    have g49 := q2 49 (by decide); have g50 := q2 50 (by decide); have g56 := q2 56 (by decide)
    refine fw_mono (fw_ite (c := 110 * U W S) ?_ ?_) (fun s h => h) le_rfl
    · intro h1
      have hφ2 := c43'.mp h1
      refine fw_mono (ph2_fw (x := x) (S := S) (st := s2) (by rw [g50, g56]; exact hac)
        (by rw [g50, g56]; exact hW) (by rw [g49, g50, g56]; exact hr) C2) ?_ (by simp only [U]; omega)
      rintro s ⟨h49, hf⟩
      refine ⟨by rw [h49, g49, g50, g56, hφ2], f2.trans hf⟩
    · intro h0
      have hφ3' : st.w 53 = 3 := by
        have : st.w 53 ≠ 2 := fun h => by have := c43'.mpr h; omega
        omega
      refine fw_mono (ph3_fw (x := x) (S := S) (st := s2) (by rw [g56]; exact hc1)
        (by rw [g50, g56]; exact hW) (by rw [g49, g50, g56]; exact hr) C2) ?_ le_rfl
      rintro s ⟨h49, hf⟩
      refine ⟨by rw [h49, g49, g50, g56, hφ3'], f2.trans hf⟩
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def WiW (i : Wd) : Prop :=
  i = 43 ∨ (46 ≤ i.val ∧ i.val ≤ 53) ∨ i = 55 ∨ i = 56 ∨ i = 58 ∨ Jk i
theorem wiW_jk : ∀ i, Jk i → WiW i := fun i h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
def trInit : List Op :=
  [.zero 55, .copy 56 8, .zero 43, .inc 43, .inc 43, .inc 43, .band 58 46 43, .eqz 58 58]
def trBody : List Op :=
  [.shr 46 46, .shr 46 46, .inc 55, .copy 43 56, .dec 43, .dec 43, .shr 43 43, .add 56 56 43,
    .zero 43, .inc 43, .inc 43, .inc 43, .band 58 46 43, .eqz 58 58]
def wTail : Prog :=
  .seq (opsP [.band 53 46 43, .copy 50 56, .dec 50, .dec 50, .shr 50 50, .add 48 56 50])
  (.seq (pw 47 48) (.seq (opsP [.dec 47, .band 49 51 47, .sub 52 51 49])
  (.seq phaseProg (.seq (opsP [.copy 53 52]) (.seq (pw 47 56)
  (.seq (opsP [.dec 47, .band 51 49 47, .sub 46 49 51, .copy 50 55])
  (.seq foutProg (opsP [.add 51 51 46, .add 51 51 53]))))))))
def wMain : Prog := .seq (opsP trInit) (.seq (.loop 58 (opsP trBody)) wTail)
def wireProg : Prog := .seq (opsP [.nez 58 46]) (.ite 58 wMain (opsP [.copy 58 58]))
theorem and3 (v : ℕ) : v &&& 3 = v % 4 := by
  have := Nat.and_two_pow_sub_one_eq_mod v 2
  simpa using this
theorem three_mod {W : ℕ} (hW : 2 ≤ W) :
    ((((0 + 1) % 2 ^ W) + 1) % 2 ^ W + 1) % 2 ^ W = 3 := by
  have : 4 ≤ 2 ^ W := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    omega
  have h1 : (0 + 1) % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (1 + 1) % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
  have h3 : (2 + 1) % 2 ^ W = 3 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
theorem wTail_fw (K : ℕ) {st : St} (h8 : 4 ≤ st.w 8) (hks : st.w 55 < K)
    (h56 : st.w 56 = Net.cs (st.w 8) (st.w 55)) (h43 : st.w 43 = 3) (hjq : st.w 46 % 4 ≠ 0)
    (hj : st.w 46 * 4 ^ st.w 55 < 4 ^ K) (hr : st.w 51 < 2 ^ Net.cs (st.w 8) K)
    (hKW : Net.cs (st.w 8) K + 1 < W) (hC : Cx W st) :
    Fw x W S wTail st (fun s =>
      s.w 51 = Net.wire (st.w 8) K (st.w 46 * 4 ^ st.w 55) (st.w 51) ∧ Frm WiW st s)
      ((K + 2) * (K + 2) * (70 * U W S) + 200 * U W S) := by
  set c0 := st.w 8 with hc0
  set ks := st.w 55 with hksd
  set jq := st.w 46 with hjqd
  set r := st.w 51 with hrd
  set c := Net.cs c0 ks with hcd
  set a := (c - 2) / 2 with had
  set T := U W S with hT
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hopT : opCost W S ≤ T := by simp only [hT, U]; omega
  have hcge : c0 ≤ c := Net.cs_ge c0 ks
  have hcK1 : Net.cs c0 (ks + 1) ≤ Net.cs c0 K := cs_mono c0 (by omega)
  have hcs1 : Net.cs c0 (ks + 1) = c + a := rfl
  have hcaW : c + a < W := by omega
  have hWbig : W < 2 ^ W := Nat.lt_two_pow_self
  have hM1W : 2 ^ (c + a) < 2 ^ W := two_pow_lt hcaW
  have hMW : 2 ^ c < 2 ^ W := two_pow_lt (by omega)
  have hKpow : 2 ^ Net.cs c0 K < 2 ^ W := two_pow_lt (by omega)
  refine fw_mono (c := 6 * opCost W S + (18 * opCost W S + (3 * opCost W S + (130 * T +
    (opCost W S + (18 * opCost W S + (4 * opCost W S + ((ks + 2) * (ks + 2) * (70 * T) +
    2 * opCost W S)))))))) ?_ (fun s h => h) ?_
  swap
  · have : (ks + 2) * (ks + 2) * (70 * T) ≤ (K + 2) * (K + 2) * (70 * T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    omega
  unfold wTail
  refine fw_seq (fw_ops [.band 53 46 43, .copy 50 56, .dec 50, .dec 50, .shr 50 50, .add 48 56 50]
    rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.band 53 46 43, .copy 50 56, .dec 50, .dec 50,
    .shr 50 50, .add 48 56 50] st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm WiW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, WiW]) st
  have a53 : s1.w 53 = jq % 4 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [h43, and3]
  have a50 : s1.w 50 = a := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [h56, dec2_mod (by omega) (by omega)]
  have a48 : s1.w 48 = c + a := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [h56, dec2_mod (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  have a51 : s1.w 51 = r := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a56 : s1.w 56 = c := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h56
  have a55 : s1.w 55 = ks := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have a8 : s1.w 8 = c0 := by rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have C1 : Cx W s1 := hC.frm (by simp [WiW, Jk]) f1
  refine fw_seq (pw_c 47 48 (by simp [Jk]) (by decide) (by decide) (by rw [a48]; omega) C1) ?_
  rintro s2 ⟨b47, h2⟩
  rw [a48] at b47
  have f2 : Frm WiW st s2 := f1.trans (frm_jk 47 (by simp [WiW]) wiW_jk h2)
  have b50 : s2.w 50 = a := by rw [h2.w 50 (by simp [Jk]), a50]
  have b51 : s2.w 51 = r := by rw [h2.w 51 (by simp [Jk]), a51]
  have b53 : s2.w 53 = jq % 4 := by rw [h2.w 53 (by simp [Jk]), a53]
  have b55 : s2.w 55 = ks := by rw [h2.w 55 (by simp [Jk]), a55]
  have b56 : s2.w 56 = c := by rw [h2.w 56 (by simp [Jk]), a56]
  have b8 : s2.w 8 = c0 := by rw [h2.w 8 (by simp [Jk]), a8]
  refine fw_seq (fw_ops [.dec 47, .band 49 51 47, .sub 52 51 49] rfl (by simp) s2) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.dec 47, .band 49 51 47, .sub 52 51 49] s2 :=
    ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm WiW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, WiW]) s2)
  have hrm : r % 2 ^ (c + a) ≤ r := Nat.mod_le _ _
  have c49 : s3.w 49 = r % 2 ^ (c + a) := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b51, b47, mask_eq r _ W hcaW]
  have c52 : s3.w 52 = r - r % 2 ^ (c + a) := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b51, b47, mask_eq r _ W hcaW, sub_mod_eq hrm (by omega)]
  have c50 : s3.w 50 = a := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b50
  have c53 : s3.w 53 = jq % 4 := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b53
  have c55 : s3.w 55 = ks := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b55
  have c56 : s3.w 56 = c := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b56
  have c8 : s3.w 8 = c0 := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b8
  have C3 : Cx W s3 := hC.frm (by simp [WiW, Jk]) f3
  have hph := phaseProg_fw (x := x) (S := S) (st := s3) (by rw [c53]; omega) (by rw [c53]; omega)
    (by rw [c50, c56]; omega) (by rw [c56]; omega) (by rw [c50, c56]; exact hcaW)
    (by rw [c49, c50, c56]; exact Nat.mod_lt _ (by positivity)) C3
  rw [c49, c50, c56, c53] at hph
  refine fw_seq hph ?_
  rintro s4 ⟨d49, h4⟩
  set r' := Net.phaseMap (2 ^ c) (2 ^ a) (jq % 4) (r % 2 ^ (c + a)) with hr'
  have f4 : Frm WiW st s4 := f3.trans (h4.mono (fun i hi => by
    rcases hi with h | h | h | h | h | h | h <;> simp [WiW, h]))
  have d52 : s4.w 52 = r - r % 2 ^ (c + a) := by rw [h4.w 52 (by simp [PhW, Jk]), c52]
  have d55 : s4.w 55 = ks := by rw [h4.w 55 (by simp [PhW, Jk]), c55]
  have d56 : s4.w 56 = c := by rw [h4.w 56 (by simp [PhW, Jk]), c56]
  have d8 : s4.w 8 = c0 := by rw [h4.w 8 (by simp [PhW, Jk]), c8]
  refine fw_seq (fw_mono (fw_ops [.copy 53 52] rfl (by simp) s4) (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = applyAll x W [.copy 53 52] s4 := ⟨_, rfl⟩
  rw [← hs5]
  have f5 : Frm WiW st s5 := f4.trans (by rw [hs5]; exact frm_ops _ _ (by simp [OkOp, WiW]) s4)
  have e53 : s5.w 53 = r - r % 2 ^ (c + a) := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d52
  have e49 : s5.w 49 = r' := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d49
  have e55 : s5.w 55 = ks := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d55
  have e56 : s5.w 56 = c := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d56
  have e8 : s5.w 8 = c0 := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d8
  have C5 : Cx W s5 := hC.frm (by simp [WiW, Jk]) f5
  refine fw_seq (pw_c 47 56 (by simp [Jk]) (by decide) (by decide) (by rw [e56]; omega) C5) ?_
  rintro s6 ⟨g47, h6⟩
  rw [e56] at g47
  have f6 : Frm WiW st s6 := f5.trans (frm_jk 47 (by simp [WiW]) wiW_jk h6)
  have g49 : s6.w 49 = r' := by rw [h6.w 49 (by simp [Jk]), e49]
  have g53 : s6.w 53 = r - r % 2 ^ (c + a) := by rw [h6.w 53 (by simp [Jk]), e53]
  have g55 : s6.w 55 = ks := by rw [h6.w 55 (by simp [Jk]), e55]
  have g8 : s6.w 8 = c0 := by rw [h6.w 8 (by simp [Jk]), e8]
  refine fw_seq (fw_ops [.dec 47, .band 51 49 47, .sub 46 49 51, .copy 50 55] rfl (by simp) s6) ?_
  rintro _ rfl
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = applyAll x W [.dec 47, .band 51 49 47, .sub 46 49 51,
    .copy 50 55] s6 := ⟨_, rfl⟩
  rw [← hs7]
  have f7 : Frm WiW st s7 := f6.trans (by rw [hs7]; exact frm_ops _ _ (by simp [OkOp, WiW]) s6)
  have hrm' : r' % 2 ^ c ≤ r' := Nat.mod_le _ _
  have hr'lt : r' < 2 ^ (c + a) := by
    have := Net.phaseMap_lt (2 ^ c) (2 ^ a) (jq % 4) (r % 2 ^ (c + a)) (by positivity)
      (by rw [Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (show a ≤ c by omega))])
      (by rw [← pow_add, add_comm]; exact Nat.mod_lt _ (by positivity))
    rw [← pow_add, add_comm a c] at this; exact this
  have k51 : s7.w 51 = r' % 2 ^ c := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [g49, g47, mask_eq r' c W (by omega)]
  have k46 : s7.w 46 = r' - r' % 2 ^ c := by
    rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [g49, g47, mask_eq r' c W (by omega), sub_mod_eq hrm' (by omega)]
  have k50 : s7.w 50 = ks := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g55
  have k53 : s7.w 53 = r - r % 2 ^ (c + a) := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g53
  have k8 : s7.w 8 = c0 := by rw [hs7]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g8
  have C7 : Cx W s7 := hC.frm (by simp [WiW, Jk]) f7
  have hfo := foutProg_fw (x := x) (S := S) (st := s7) (by rw [k8]; omega)
    (by rw [k8, k50]; have := cs_mono c0 (show ks ≤ K by omega); omega)
    (by rw [k8, k50, k51]; exact Nat.mod_lt _ (by positivity)) C7
  rw [k8, k50, k51] at hfo
  refine fw_seq hfo ?_
  rintro s8 ⟨m51, h8'⟩
  have m46 : s8.w 46 = r' - r' % 2 ^ c := by rw [h8'.w 46 (by simp [FoW, Jk]), k46]
  have m53 : s8.w 53 = r - r % 2 ^ (c + a) := by rw [h8'.w 53 (by simp [FoW, Jk]), k53]
  have f8 : Frm WiW st s8 := f7.trans (h8'.mono (fun i hi => by
    rcases hi with h | h | h | h
    · simp [WiW, h]
    · right; left; omega
    · simp [WiW, h]
    · exact wiW_jk i h))
  refine fw_mono (fw_ops [.add 51 51 46, .add 51 51 53] rfl (by simp) s8) ?_ (by simp)
  rintro _ rfl
  refine ⟨?_, f8.trans (frm_ops _ _ (by simp [OkOp, WiW]) s8)⟩
  obtain ⟨q, hq⟩ : ∃ q, jq = 4 * q + jq % 4 := ⟨jq / 4, by omega⟩
  have hjeq : jq * 4 ^ ks = 4 ^ ks * (4 * q + jq % 4) := by rw [mul_comm, ← hq]
  have hwc := wire_closed c0 K ks q (jq % 4) r (by omega) (by omega) (by rw [← hjeq]; exact hj) hr
  have hwlt := Net.wire_lt c0 K (jq * 4 ^ ks) r h8 hj hr
  rw [← hjeq] at hwc
  have hs1' : 2 ^ Net.as c0 ks = 2 ^ a := rfl
  rw [hs1', hcs1] at hwc
  have hd1 := Nat.mod_add_div r (2 ^ (c + a))
  have hd2 := Nat.mod_add_div r' (2 ^ c)
  have hv : r' % 2 ^ c + 2 ^ c * (r' / 2 ^ c) = r' := hd2
  have hval : Net.wire c0 K (jq * 4 ^ ks) r =
      Net.fout c0 ks (r' % 2 ^ c) + (r' - r' % 2 ^ c) + (r - r % 2 ^ (c + a)) := by
    rw [hwc]
    have e1 : r / 2 ^ (c + a) * 2 ^ (c + a) = r - r % 2 ^ (c + a) := by
      rw [mul_comm]; omega
    have e2 : r' / 2 ^ c * 2 ^ c = r' - r' % 2 ^ c := by rw [mul_comm]; omega
    rw [e1, e2]; ring
  ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
  rw [m51, m46, m53]
  rw [hval] at hwlt
  have q1 : (Net.fout c0 ks (r' % 2 ^ c) + (r' - r' % 2 ^ c)) % 2 ^ W =
      Net.fout c0 ks (r' % 2 ^ c) + (r' - r' % 2 ^ c) := Nat.mod_eq_of_lt (by omega)
  rw [q1, Nat.mod_eq_of_lt (by omega), hval]
theorem pow4_lt {a b : ℕ} (h : 4 ^ a < 4 ^ b) : a < b :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp h
theorem wMain_fw (K : ℕ) {st : St} (h8 : 4 ≤ st.w 8) (hj0 : st.w 46 ≠ 0) (hj : st.w 46 < 4 ^ K)
    (hr : st.w 51 < 2 ^ Net.cs (st.w 8) K) (hKW : Net.cs (st.w 8) K + 1 < W) (hC : Cx W st) :
    Fw x W S wMain st (fun s =>
      s.w 51 = Net.wire (st.w 8) K (st.w 46) (st.w 51) ∧ Frm WiW st s)
      ((K + 2) * (K + 2) * (100 * U W S)) := by
  set c0 := st.w 8 with hc0
  set j := st.w 46 with hjd
  set r := st.w 51 with hrd
  set T := U W S with hT
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hopT : opCost W S ≤ T := by simp only [hT, U]; omega
  have hctT : ctlCost ≤ T := by simp only [hT, U]; omega
  have hWbig : W < 2 ^ W := Nat.lt_two_pow_self
  have hK1 : 1 ≤ K := by
    by_contra h; have : K = 0 := by omega
    rw [this] at hj; simp at hj; omega
  have hKc : K ≤ Net.cs c0 K := le_cs c0 K h8
  have hW2 : 2 ≤ W := by omega
  let Inv : St → Prop := fun s => s.w 46 * 4 ^ s.w 55 = j ∧ s.w 56 = Net.cs c0 (s.w 55) ∧
    s.w 43 = 3 ∧ s.w 58 = (if s.w 46 % 4 = 0 then 1 else 0) ∧ s.w 55 < K ∧ s.w 51 = r ∧
    s.w 8 = c0 ∧ Frm WiW st s
  have hI0 : Inv (applyAll x W trInit st) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, frm_ops _ _ (by simp [OkOp, WiW, trInit]) st⟩
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp; rfl
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact three_mod hW2
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [three_mod hW2, and3]
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); omega
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
    · unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rfl
  have hbody : ∀ s, Inv s → s.w 58 % 2 = 1 →
      Fw x W S (opsP trBody) s (fun s' => Inv s' ∧ K - s'.w 55 < K - s.w 55) (14 * opCost W S) := by
    rintro s ⟨h46, h56, h43, h58, h55, h51, h8s, hf⟩ hc
    have hq : s.w 46 % 4 = 0 := by
      by_contra h; rw [h58, if_neg h] at hc; simp at hc
    have hne : s.w 46 ≠ 0 := by intro h; rw [h] at h46; simp at h46; omega
    have hge4 : 4 ≤ s.w 46 := by omega
    have hk1 : s.w 55 + 1 < K := by
      apply pow4_lt
      rw [pow_succ]
      have : 4 ^ s.w 55 * 4 ≤ s.w 46 * 4 ^ s.w 55 := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hge4
      omega
    have hcsK : Net.cs c0 (s.w 55 + 1) ≤ Net.cs c0 K := cs_mono c0 (by omega)
    have hcsk : Net.cs c0 (s.w 55) ≤ Net.cs c0 (s.w 55 + 1) := cs_mono c0 (by omega)
    have hcs1 : Net.cs c0 (s.w 55 + 1) = Net.cs c0 (s.w 55) + (Net.cs c0 (s.w 55) - 2) / 2 := rfl
    have hge := Net.cs_ge c0 (s.w 55)
    refine fw_mono (fw_ops trBody rfl (by simp [trBody]) s) ?_ (by simp [trBody])
    rintro _ rfl
    have e55 : (applyAll x W trBody s).w 55 = s.w 55 + 1 := by
      unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [Nat.mod_eq_of_lt (by omega)]
    have e46 : (applyAll x W trBody s).w 46 = s.w 46 / 4 := by
      unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hf.trans (frm_ops _ _ (by simp [OkOp, WiW, trBody]) s)⟩, ?_⟩
    · rw [e46, e55, pow_succ, ← h46]
      have := Nat.div_add_mod (s.w 46) 4
      rw [hq] at this
      calc s.w 46 / 4 * (4 ^ s.w 55 * 4) = 4 * (s.w 46 / 4) * 4 ^ s.w 55 := by ring
        _ = s.w 46 * 4 ^ s.w 55 := by rw [Nat.add_zero] at this; rw [this]
    · rw [e55]; unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
      rw [h56, dec2_mod (by omega) (by omega), Nat.mod_eq_of_lt (by omega), hcs1]
    · unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact three_mod hW2
    · have h4 : s.w 46 / 2 / 2 = s.w 46 / 4 := by omega
      rw [e46]; unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [three_mod hW2, and3, h4]
    · rw [e55]; omega
    · unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h51
    · unfold trBody; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact h8s
    · rw [e55]; omega
  have hloop := fw_loop (x := x) (S := S) (k := 58) Inv (fun s => K - s.w 55) (14 * opCost W S)
    hI0 hbody
  have e55 : (applyAll x W trInit st).w 55 = 0 := by unfold trInit; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
  rw [e55] at hloop
  unfold wMain
  have hcost : 8 * opCost W S + ((K + 1) * (14 * opCost W S + ctlCost) +
      ((K + 2) * (K + 2) * (70 * T) + 200 * T)) ≤ (K + 2) * (K + 2) * (100 * T) := by
    have h1 : (K + 1) * (14 * opCost W S + ctlCost) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (K + 1) * (15 * T) + 208 * T ≤ (K + 2) * (K + 2) * (30 * T) := by
      have hk : (K + 1) * 15 + 208 ≤ (K + 2) * (K + 2) * 30 := by nlinarith
      have := Nat.mul_le_mul_right T hk
      calc (K + 1) * (15 * T) + 208 * T = ((K + 1) * 15 + 208) * T := by ring
        _ ≤ (K + 2) * (K + 2) * 30 * T := this
        _ = (K + 2) * (K + 2) * (30 * T) := by ring
    have h3 : (K + 2) * (K + 2) * (100 * T) = (K + 2) * (K + 2) * (70 * T) +
      (K + 2) * (K + 2) * (30 * T) := by ring
    omega
  refine fw_mono (Q := fun s => s.w 51 = Net.wire c0 K j r ∧ Frm WiW st s)
    (fw_seq (fw_mono (fw_ops trInit rfl (by simp [trInit]) st) (fun s h => h)
      (c' := 8 * opCost W S) (by simp [trInit])) (fun s h => ?_)) (fun s h => h) hcost
  rw [h]
  refine fw_seq hloop ?_
  rintro s1 ⟨⟨h46, h56, h43, h58, h55, h51, h8s, hf⟩, hc⟩
  have hq : s1.w 46 % 4 ≠ 0 := by
    intro h; rw [h58, if_pos h] at hc; simp at hc
  have C1 : Cx W s1 := hC.frm (by simp [WiW, Jk]) hf
  have ht := wTail_fw (x := x) (S := S) K (st := s1) (by rw [h8s]; exact h8) h55
    (by rw [h8s]; exact h56) h43 hq (by rw [h46]; exact hj) (by rw [h8s, h51]; exact hr)
    (by rw [h8s]; exact hKW) C1
  rw [h8s, h46, h51] at ht
  exact fw_mono ht (fun s' h' => ⟨h'.1, hf.trans h'.2⟩) le_rfl
theorem wireProg_fw (K : ℕ) {st : St} (h8 : 4 ≤ st.w 8) (hj : st.w 46 < 4 ^ K)
    (hr : st.w 51 < 2 ^ Net.cs (st.w 8) K) (hKW : Net.cs (st.w 8) K + 1 < W) (hC : Cx W st) :
    Fw x W S wireProg st (fun s =>
      s.w 51 = Net.wire (st.w 8) K (st.w 46) (st.w 51) ∧ Frm WiW st s)
      ((K + 2) * (K + 2) * (101 * U W S)) := by
  have hco : ctlCost ≤ opCost W S := ctl_le_op
  have hcost : opCost W S + ((K + 2) * (K + 2) * (100 * U W S) + ctlCost) ≤
      (K + 2) * (K + 2) * (101 * U W S) := by
    have : U W S ≤ (K + 2) * (K + 2) * U W S := Nat.le_mul_of_pos_left _ (by positivity)
    have e : (K + 2) * (K + 2) * (101 * U W S) = (K + 2) * (K + 2) * (100 * U W S) +
      (K + 2) * (K + 2) * U W S := by ring
    simp only [U] at *; omega
  refine fw_mono (fw_seq (fw_mono (fw_ops [.nez 58 46] rfl (by simp) st) (fun s h => h)
    (c' := opCost W S) (by simp)) (fun s h => ?_)) (fun s h => h) hcost
  subst h
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.nez 58 46] st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm WiW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, WiW]) st
  have q : ∀ i : Wd, i ≠ 58 → s1.w i = st.w i := by intro i hi; rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); simp [hi]
  have c58 : s1.w 58 % 2 = 1 ↔ st.w 46 ≠ 0 := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); by_cases h : st.w 46 = 0 <;> simp [h]
  have C1 : Cx W s1 := hC.frm (by simp [WiW, Jk]) f1
  refine fw_ite ?_ ?_
  · intro h1
    have hm := wMain_fw (x := x) (S := S) K (st := s1) (by rw [q 8 (by decide)]; exact h8)
      (by rw [q 46 (by decide)]; exact c58.mp h1) (by rw [q 46 (by decide)]; exact hj)
      (by rw [q 51 (by decide), q 8 (by decide)]; exact hr) (by rw [q 8 (by decide)]; exact hKW) C1
    rw [q 8 (by decide), q 46 (by decide), q 51 (by decide)] at hm
    exact fw_mono hm (fun s' h' => ⟨h'.1, f1.trans h'.2⟩) le_rfl
  · intro h0
    have hj0 : st.w 46 = 0 := by by_contra h; have := c58.mpr h; omega
    refine fw_mono (fw_ops [.copy 58 58] rfl (by simp) s1) ?_ ?_
    · rintro _ rfl
      refine ⟨?_, f1.trans (frm_ops _ _ (by simp [OkOp, WiW]) s1)⟩
      ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [q 51 (by decide), hj0, wire_zero]
    · have : U W S ≤ (K + 2) * (K + 2) * (100 * U W S) := by
        have : 1 ≤ (K + 2) * (K + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
      simp only [U] at *; simp; omega
end CS494S.RCE
end

section
set_option autoImplicit false
namespace CS494S.RCE
open CS494S CS494S.EV CS494S.EVA
variable {x : List Bool} {W S : ℕ}
def FlW (i : Wd) : Prop := i = 48 ∨ i = 49 ∨ (53 ≤ i.val ∧ i.val ≤ 57) ∨ Jk i
theorem flW_jk : ∀ i, Jk i → FlW i := fun i h => Or.inr (Or.inr (Or.inr h))
def fldProg : Prog :=
  .seq (opsP [.copy 48 13, .dec 48, .band 57 41 48]) (.seq (shR 49 41 10)
  (.seq (opsP [.copy 48 11, .dec 48, .band 56 49 48]) (.seq (shR 49 49 8)
  (.seq (opsP [.band 55 49 48]) (.seq (shR 49 49 8)
  (opsP [.zero 48, .inc 48, .shl 48 48, .shl 48 48, .shl 48 48, .shl 48 48, .shl 48 48, .dec 48,
    .band 54 49 48, .shr 53 49, .shr 53 53, .shr 53 53, .shr 53 53, .shr 53 53]))))))
theorem fldProg_fw {st : St} (hW6 : 6 ≤ W) (h13 : st.w 13 = 2 ^ st.w 10) (h11 : st.w 11 = 2 ^ st.w 8)
    (h10 : st.w 10 < W) (h8 : st.w 8 < W) (hi : st.w 41 < 2 ^ W) (hC : Cx W st) :
    Fw x W S fldProg st (fun s =>
      s.w 57 = st.w 41 % st.w 13 ∧ s.w 56 = st.w 41 / st.w 13 % st.w 11 ∧
      s.w 55 = st.w 41 / st.w 13 / st.w 11 % st.w 11 ∧
      s.w 54 = st.w 41 / st.w 13 / st.w 11 / st.w 11 % 32 ∧
      s.w 53 = st.w 41 / st.w 13 / st.w 11 / st.w 11 / 32 ∧ Frm FlW st s) (100 * opCost W S) := by
  have hXW : st.w 13 < 2 ^ W := by rw [h13]; exact two_pow_lt h10
  have hgW : st.w 11 < 2 ^ W := by rw [h11]; exact two_pow_lt h8
  refine fw_mono (c := 3 * opCost W S + (16 * opCost W S + (3 * opCost W S + (16 * opCost W S +
    (opCost W S + (16 * opCost W S + 14 * opCost W S)))))) ?_ (fun s h => h) (by omega)
  unfold fldProg
  refine fw_seq (fw_ops [.copy 48 13, .dec 48, .band 57 41 48] rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.copy 48 13, .dec 48, .band 57 41 48] st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm FlW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, FlW]) st
  have a57 : s1.w 57 = st.w 41 % st.w 13 := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [h13, mask_eq _ _ W h10]
  have C1 : Cx W s1 := hC.frm (by simp [FlW, Jk]) f1
  have p41 : s1.w 41 = st.w 41 := f1.w 41 (by simp [FlW, Jk])
  have p10 : s1.w 10 = st.w 10 := f1.w 10 (by simp [FlW, Jk])
  refine fw_seq (shR_c 49 41 10 (by simp [Jk]) (by rw [p41]; exact hi) (by rw [p10]; omega) C1) ?_
  rintro s2 ⟨b49, h2⟩
  rw [p41, p10, ← h13] at b49
  have f2 : Frm FlW st s2 := f1.trans (frm_jk 49 (by simp [FlW]) flW_jk h2)
  have b57 : s2.w 57 = st.w 41 % st.w 13 := by rw [h2.w 57 (by simp [Jk]), a57]
  have C2 : Cx W s2 := hC.frm (by simp [FlW, Jk]) f2
  refine fw_seq (fw_ops [.copy 48 11, .dec 48, .band 56 49 48] rfl (by simp) s2) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.copy 48 11, .dec 48, .band 56 49 48] s2 := ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm FlW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, FlW]) s2)
  have p11 : s2.w 11 = st.w 11 := f2.w 11 (by simp [FlW, Jk])
  have c56 : s3.w 56 = st.w 41 / st.w 13 % st.w 11 := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b49, p11, h11, mask_eq _ _ W h8]
  have c48 : s3.w 48 = (2 ^ st.w 8 + (2 ^ W - 1)) % 2 ^ W := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [p11, h11]
  have c49 : s3.w 49 = st.w 41 / st.w 13 := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b49
  have c57 : s3.w 57 = st.w 41 % st.w 13 := by rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact b57
  have C3 : Cx W s3 := hC.frm (by simp [FlW, Jk]) f3
  have p8 : s3.w 8 = st.w 8 := f3.w 8 (by simp [FlW, Jk])
  have hdiv1 : st.w 41 / st.w 13 < 2 ^ W := lt_of_le_of_lt (Nat.div_le_self _ _) hi
  refine fw_seq (shR_c 49 49 8 (by simp [Jk]) (by rw [c49]; exact hdiv1) (by rw [p8]; omega) C3) ?_
  rintro s4 ⟨d49, h4⟩
  rw [c49, p8, ← h11] at d49
  have f4 : Frm FlW st s4 := f3.trans (frm_jk 49 (by simp [FlW]) flW_jk h4)
  have d48 : s4.w 48 = (2 ^ st.w 8 + (2 ^ W - 1)) % 2 ^ W := by rw [h4.w 48 (by simp [Jk]), c48]
  have d56 : s4.w 56 = st.w 41 / st.w 13 % st.w 11 := by rw [h4.w 56 (by simp [Jk]), c56]
  have d57 : s4.w 57 = st.w 41 % st.w 13 := by rw [h4.w 57 (by simp [Jk]), c57]
  refine fw_seq (fw_mono (fw_ops [.band 55 49 48] rfl (by simp) s4) (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = applyAll x W [.band 55 49 48] s4 := ⟨_, rfl⟩
  rw [← hs5]
  have f5 : Frm FlW st s5 := f4.trans (by rw [hs5]; exact frm_ops _ _ (by simp [OkOp, FlW]) s4)
  have e55 : s5.w 55 = st.w 41 / st.w 13 / st.w 11 % st.w 11 := by
    rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [d49, d48, mask_eq _ _ W h8, h11]
  have e49 : s5.w 49 = st.w 41 / st.w 13 / st.w 11 := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d49
  have e56 : s5.w 56 = st.w 41 / st.w 13 % st.w 11 := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d56
  have e57 : s5.w 57 = st.w 41 % st.w 13 := by rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact d57
  have C5 : Cx W s5 := hC.frm (by simp [FlW, Jk]) f5
  have p8' : s5.w 8 = st.w 8 := f5.w 8 (by simp [FlW, Jk])
  have hdiv2 : st.w 41 / st.w 13 / st.w 11 < 2 ^ W :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hdiv1
  refine fw_seq (shR_c 49 49 8 (by simp [Jk]) (by rw [e49]; exact hdiv2) (by rw [p8']; omega) C5) ?_
  rintro s6 ⟨g49, h6⟩
  rw [e49, p8', ← h11] at g49
  have f6 : Frm FlW st s6 := f5.trans (frm_jk 49 (by simp [FlW]) flW_jk h6)
  have g55 : s6.w 55 = st.w 41 / st.w 13 / st.w 11 % st.w 11 := by rw [h6.w 55 (by simp [Jk]), e55]
  have g56 : s6.w 56 = st.w 41 / st.w 13 % st.w 11 := by rw [h6.w 56 (by simp [Jk]), e56]
  have g57 : s6.w 57 = st.w 41 % st.w 13 := by rw [h6.w 57 (by simp [Jk]), e57]
  refine fw_mono (fw_ops [.zero 48, .inc 48, .shl 48 48, .shl 48 48, .shl 48 48, .shl 48 48,
    .shl 48 48, .dec 48, .band 54 49 48, .shr 53 49, .shr 53 53, .shr 53 53, .shr 53 53,
    .shr 53 53] rfl (by simp) s6) ?_ (by simp)
  rintro _ rfl
  have h64 : 64 ≤ 2 ^ W := by
    have : 2 ^ 6 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW6
    simpa using this
  have m1 : (0 + 1) % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 * 1 % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
  have m4 : 2 * 2 % 2 ^ W = 4 := Nat.mod_eq_of_lt (by omega)
  have m8 : 2 * 4 % 2 ^ W = 8 := Nat.mod_eq_of_lt (by omega)
  have m16 : 2 * 8 % 2 ^ W = 16 := Nat.mod_eq_of_lt (by omega)
  have m32 : 2 * 16 % 2 ^ W = 32 := Nat.mod_eq_of_lt (by omega)
  have m31 : (32 + (2 ^ W - 1)) % 2 ^ W = 31 := dec_mod (by norm_num) (by omega)
  have a31 : ∀ v : ℕ, v &&& 31 = v % 32 := fun v => by
    have := Nat.and_two_pow_sub_one_eq_mod v 5; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, f6.trans (frm_ops _ _ (by simp [OkOp, FlW]) s6)⟩
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g57
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g56
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); exact g55
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [m1, m2, m4, m8, m16, m32, m31, a31, g49]
  · ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [g49]; omega
def EnW (i : Wd) : Prop := i = 43 ∨ Jk i
def encProg : Prog :=
  .seq (opsP [.copy 43 48, .shl 43 43, .shl 43 43, .shl 43 43, .shl 43 43, .shl 43 43,
    .add 43 43 49]) (.seq (shL 43 43 8) (.seq (opsP [.add 43 43 50]) (.seq (shL 43 43 8)
  (.seq (opsP [.add 43 43 51]) (.seq (shL 43 43 10) (opsP [.add 43 43 52]))))))
def encV (G kd a b x' g X : ℕ) : ℕ := (((G * 32 + kd) * g + a) * g + b) * X + x'
theorem encProg_fw {st : St} (h8 : st.w 8 ≤ W) (h10 : st.w 10 ≤ W)
    (hE : encV (st.w 48) (st.w 49) (st.w 50) (st.w 51) (st.w 52) (2 ^ st.w 8) (2 ^ st.w 10) < 2 ^ W)
    (hC : Cx W st) :
    Fw x W S encProg st (fun s =>
      s.w 43 = encV (st.w 48) (st.w 49) (st.w 50) (st.w 51) (st.w 52) (2 ^ st.w 8) (2 ^ st.w 10) ∧
      Frm EnW st s) (60 * opCost W S) := by
  set G := st.w 48
  set kd := st.w 49
  set a := st.w 50
  set b := st.w 51
  set x' := st.w 52
  set g := 2 ^ st.w 8 with hg
  set X := 2 ^ st.w 10 with hX
  have hgp : 0 < g := by positivity
  have hXp : 0 < X := by positivity
  unfold encV at hE ⊢
  have b1 : ((G * 32 + kd) * g + a) * g + b ≤ (((G * 32 + kd) * g + a) * g + b) * X + x' := by
    have := Nat.le_mul_of_pos_right (((G * 32 + kd) * g + a) * g + b) hXp; omega
  have b2 : (G * 32 + kd) * g + a ≤ ((G * 32 + kd) * g + a) * g + b := by
    have := Nat.le_mul_of_pos_right ((G * 32 + kd) * g + a) hgp; omega
  have b3 : G * 32 + kd ≤ (G * 32 + kd) * g + a := by
    have := Nat.le_mul_of_pos_right (G * 32 + kd) hgp; omega
  refine fw_mono (c := 7 * opCost W S + (16 * opCost W S + (opCost W S + (16 * opCost W S +
    (opCost W S + (16 * opCost W S + opCost W S)))))) ?_ (fun s h => h) (by omega)
  unfold encProg
  refine fw_seq (fw_ops [.copy 43 48, .shl 43 43, .shl 43 43, .shl 43 43, .shl 43 43, .shl 43 43,
    .add 43 43 49] rfl (by simp) st) ?_
  rintro _ rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = applyAll x W [.copy 43 48, .shl 43 43, .shl 43 43, .shl 43 43,
    .shl 43 43, .shl 43 43, .add 43 43 49] st := ⟨_, rfl⟩
  rw [← hs1]
  have f1 : Frm EnW st s1 := by rw [hs1]; exact frm_ops _ _ (by simp [OkOp, EnW]) st
  have a43 : s1.w 43 = G * 32 + kd := by
    rw [hs1]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]))
    have e : ∀ k ≤ 5, G * 2 ^ k < 2 ^ W := fun k hk => by
      have : G * 2 ^ k ≤ G * 32 := Nat.mul_le_mul_left _ (by
        calc 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
          _ = 32 := by norm_num)
      omega
    rw [Nat.mod_eq_of_lt (show 2 * G < 2 ^ W by have := e 1 (by norm_num); simp at this; omega)]
    rw [Nat.mod_eq_of_lt (show 2 * (2 * G) < 2 ^ W by have := e 2 (by norm_num); simp at this; omega)]
    rw [Nat.mod_eq_of_lt (show 2 * (2 * (2 * G)) < 2 ^ W by
      have := e 3 (by norm_num); simp at this; omega)]
    rw [Nat.mod_eq_of_lt (show 2 * (2 * (2 * (2 * G))) < 2 ^ W by
      have := e 4 (by norm_num); simp at this; omega)]
    rw [Nat.mod_eq_of_lt (show 2 * (2 * (2 * (2 * (2 * G)))) < 2 ^ W by
      have := e 5 (by norm_num); simp at this; omega)]
    rw [Nat.mod_eq_of_lt (show 2 * (2 * (2 * (2 * (2 * G)))) + kd < 2 ^ W by omega)]
    ring
  have C1 : Cx W s1 := hC.frm (by simp [EnW, Jk]) f1
  have p8 : s1.w 8 = st.w 8 := f1.w 8 (by simp [EnW, Jk])
  have p10 : s1.w 10 = st.w 10 := f1.w 10 (by simp [EnW, Jk])
  have p50 : s1.w 50 = a := f1.w 50 (by simp [EnW, Jk])
  have p51 : s1.w 51 = b := f1.w 51 (by simp [EnW, Jk])
  have p52 : s1.w 52 = x' := f1.w 52 (by simp [EnW, Jk])
  have hm1 : (G * 32 + kd) * g < 2 ^ W := by
    have := Nat.le_mul_of_pos_right ((G * 32 + kd) * g + a) hgp; nlinarith
  refine fw_seq (shL_c 43 43 8 (by simp [Jk]) (by rw [a43, p8]; exact hm1) (by rw [p8]; exact h8)
    C1) ?_
  rintro s2 ⟨b43, h2⟩
  rw [a43, p8, ← hg] at b43
  have f2 : Frm EnW st s2 := f1.trans (frm_jk 43 (by simp [EnW]) (fun i h => Or.inr h) h2)
  have C2 : Cx W s2 := hC.frm (by simp [EnW, Jk]) f2
  refine fw_seq (fw_mono (fw_ops [.add 43 43 50] rfl (by simp) s2) (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = applyAll x W [.add 43 43 50] s2 := ⟨_, rfl⟩
  rw [← hs3]
  have f3 : Frm EnW st s3 := f2.trans (by rw [hs3]; exact frm_ops _ _ (by simp [OkOp, EnW]) s2)
  have c43 : s3.w 43 = (G * 32 + kd) * g + a := by
    rw [hs3]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [b43, f2.w 50 (by simp [EnW, Jk]), Nat.mod_eq_of_lt (by omega)]
  have C3 : Cx W s3 := hC.frm (by simp [EnW, Jk]) f3
  have hm2 : ((G * 32 + kd) * g + a) * g < 2 ^ W := by
    have := Nat.le_mul_of_pos_right (((G * 32 + kd) * g + a) * g + b) hXp; nlinarith
  refine fw_seq (shL_c 43 43 8 (by simp [Jk]) (by rw [c43, f3.w 8 (by simp [EnW, Jk])]; exact hm2)
    (by rw [f3.w 8 (by simp [EnW, Jk])]; exact h8) C3) ?_
  rintro s4 ⟨d43, h4⟩
  rw [c43, f3.w 8 (by simp [EnW, Jk]), ← hg] at d43
  have f4 : Frm EnW st s4 := f3.trans (frm_jk 43 (by simp [EnW]) (fun i h => Or.inr h) h4)
  have C4 : Cx W s4 := hC.frm (by simp [EnW, Jk]) f4
  refine fw_seq (fw_mono (fw_ops [.add 43 43 51] rfl (by simp) s4) (fun s h => h) (by simp)) ?_
  rintro _ rfl
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = applyAll x W [.add 43 43 51] s4 := ⟨_, rfl⟩
  rw [← hs5]
  have f5 : Frm EnW st s5 := f4.trans (by rw [hs5]; exact frm_ops _ _ (by simp [OkOp, EnW]) s4)
  have e43 : s5.w 43 = ((G * 32 + kd) * g + a) * g + b := by
    rw [hs5]; ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [d43, f4.w 51 (by simp [EnW, Jk]), Nat.mod_eq_of_lt (by omega)]
  have C5 : Cx W s5 := hC.frm (by simp [EnW, Jk]) f5
  have hm3 : (((G * 32 + kd) * g + a) * g + b) * X < 2 ^ W := by omega
  refine fw_seq (shL_c 43 43 10 (by simp [Jk]) (by rw [e43, f5.w 10 (by simp [EnW, Jk])]; exact hm3)
    (by rw [f5.w 10 (by simp [EnW, Jk])]; exact h10) C5) ?_
  rintro s6 ⟨g43, h6⟩
  rw [e43, f5.w 10 (by simp [EnW, Jk]), ← hX] at g43
  have f6 : Frm EnW st s6 := f5.trans (frm_jk 43 (by simp [EnW]) (fun i h => Or.inr h) h6)
  refine fw_mono (fw_ops [.add 43 43 52] rfl (by simp) s6) ?_ (by simp)
  rintro _ rfl
  refine ⟨?_, f6.trans (frm_ops _ _ (by simp [OkOp, EnW]) s6)⟩
  ((simp only [applyAll_cons, applyAll_nil, Op.apply, set_w] <;> try simp only [Fin.isValue, Fin.reduceEq, if_true, if_false])); rw [g43, f6.w 52 (by simp [EnW, Jk]), Nat.mod_eq_of_lt hE]
end CS494S.RCE
end


