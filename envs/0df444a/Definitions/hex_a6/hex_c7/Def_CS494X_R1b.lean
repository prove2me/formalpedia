-- Prove2me | Definitions.hex_a6.hex_c7.Def_CS494X_R1b
-- name    : CS494X_R1b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:06:17.85172+00:00
-- url     : https://prove2.me/theorems/a6c7abeb-4a38-4b26-a888-21042ee5f6b9
-- title:
--   Catalytic sorting machine library, part R1b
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

import Definitions.hex_da.hex_5a.Def_CS494X_A1
import Definitions.hex_8f.hex_e9.Def_CatalyticSorting494_Sorting_SortingInstance

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S
variable {x : List Bool} {W S : ℕ}
@[simp] theorem set_w (st : St) (d i : Wd) (v : ℕ) :
    (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem set_ia (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
@[simp] theorem set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
def ops : List Op → Prog
  | [] => .op (.copy 111 111)
  | [o] => .op o
  | o :: os => .seq (.op o) (ops os)
def applyAll (x : List Bool) (W : ℕ) : List Op → St → St
  | [], st => st
  | o :: os, st => applyAll x W os (o.apply x W st)
def NoStk : Op → Prop
  | .push _ => False
  | .pop _ => False
  | _ => True
theorem valid_of_noStk {o : Op} (h : NoStk o) (st : St) : o.Valid S st := by
  cases o <;> simp_all [NoStk, Op.Valid]
theorem copy_self (st : St) (d : Wd) : (Op.copy d d).apply x W st = st := by
  cases st; simp [Op.apply, St.set]
theorem run_ops (os : List Op) (h : ∀ o ∈ os, NoStk o) (st : St) :
    Run x W S (ops os) st (applyAll x W os st) (max 1 os.length * opCost W S) := by
  induction os generalizing st with
  | nil =>
    have := Run.op (x := x) (W := W) (S := S) (o := .copy 111 111) (st := st) trivial
    simpa [ops, applyAll, copy_self] using this
  | cons o os ih =>
    cases os with
    | nil =>
      simpa [ops, applyAll] using
        Run.op (x := x) (W := W) (S := S) (st := st) (valid_of_noStk (h o (by simp)) st)
    | cons o' os' =>
      have h1 := Run.op (x := x) (W := W) (S := S) (st := st) (valid_of_noStk (h o (by simp)) st)
      have h2 := ih (fun o h' => h o (List.mem_cons_of_mem _ h')) (o.apply x W st)
      have e : max 1 (o :: o' :: os').length * opCost W S =
          opCost W S + max 1 (o' :: os').length * opCost W S := by
        simp only [List.length_cons]
        rw [max_eq_right (by omega), max_eq_right (by omega)]; ring
      rw [e]
      exact Run.seq h1 h2
theorem run_loop (k : Wd) (P : Prog) (Inv : St → Prop) (μ : St → ℕ) (cb : ℕ)
    (body : ∀ st, Inv st → st.w k % 2 = 1 →
      ∃ st' c, Run x W S P st st' c ∧ Inv st' ∧ μ st' < μ st ∧ c ≤ cb) :
    ∀ st, Inv st → ∃ st' c, Run x W S (.loop k P) st st' c ∧ Inv st' ∧ st'.w k % 2 = 0 ∧
      c ≤ (μ st + 1) * (cb + ctlCost) := by
  have H : ∀ n st, Inv st → μ st ≤ n → ∃ st' c, Run x W S (.loop k P) st st' c ∧ Inv st' ∧
      st'.w k % 2 = 0 ∧ c ≤ (μ st + 1) * (cb + ctlCost) := by
    intro n
    induction n with
    | zero =>
      intro st hi hμ
      rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
      · exact ⟨st, ctlCost, Run.loopF hb, hi, hb, by nlinarith⟩
      · obtain ⟨st1, c1, _, _, hlt, _⟩ := body st hi hb
        omega
    | succ n ih =>
      intro st hi hμ
      rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
      · exact ⟨st, ctlCost, Run.loopF hb, hi, hb, by nlinarith⟩
      · obtain ⟨st1, c1, hr, hi1, hlt, hc1⟩ := body st hi hb
        obtain ⟨st2, c2, hr2, hi2, hb2, hc2⟩ := ih st1 hi1 (by omega)
        refine ⟨st2, c1 + c2 + ctlCost, Run.loopT hb hr hr2, hi2, hb2, ?_⟩
        have : (μ st1 + 1) * (cb + ctlCost) ≤ μ st * (cb + ctlCost) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
  intro st hi
  exact H _ st hi le_rfl
def Keep (M : Wd → Prop) (st st' : St) : Prop := ∀ i, ¬ M i → st'.w i = st.w i
theorem Keep.refl (M : Wd → Prop) (st : St) : Keep M st st := fun _ _ => rfl
theorem Keep.trans {M : Wd → Prop} {a b c : St} (h1 : Keep M a b) (h2 : Keep M b c) :
    Keep M a c := fun i hi => (h2 i hi).trans (h1 i hi)
theorem Keep.mono {M M' : Wd → Prop} {a b : St} (h : Keep M a b) (hm : ∀ i, M i → M' i) :
    Keep M' a b := fun i hi => h i (fun h' => hi (hm i h'))
theorem lt_pow_mono {a k W : ℕ} (h : a < 2 ^ k) (hk : k ≤ W) : a < 2 ^ W :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hk)
theorem mod_of_lt' {a W : ℕ} (h : a < 2 ^ W) : a % 2 ^ W = a := Nat.mod_eq_of_lt h
end CS494S.RL
namespace CS494S.RL
open CS494S
variable {x : List Bool} {W S : ℕ}
theorem run_ops2 (os : List Op) (h : ∀ o ∈ os, NoStk o) (hne : os ≠ []) (st : St) :
    Run x W S (ops os) st (applyAll x W os st) (os.length * opCost W S) := by
  have := run_ops (x := x) (W := W) (S := S) os h st
  rwa [max_eq_right (List.length_pos_iff.mpr hne)] at this
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S
variable {x : List Bool} {W S : ℕ}
theorem ctl_le : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
def Bd (W : ℕ) (st : St) : Prop := ∀ i, st.w i < 2 ^ W
def Fr (M : Wd → Prop) (st st' : St) : Prop :=
  Keep M st st' ∧ st'.ia = st.ia ∧ st'.da = st.da ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk
theorem Fr.refl (M : Wd → Prop) (st : St) : Fr M st st := ⟨Keep.refl _ _, rfl, rfl, rfl, rfl⟩
theorem Fr.trans {M : Wd → Prop} {a b c : St} (h1 : Fr M a b) (h2 : Fr M b c) : Fr M a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩
theorem Fr.mono {M M' : Wd → Prop} {a b : St} (h : Fr M a b) (hm : ∀ i, M i → M' i) : Fr M' a b :=
  ⟨h.1.mono hm, h.2⟩
theorem Fr.set {M : Wd → Prop} {a b : St} (h : Fr M a b) (d : Wd) (hd : M d) (v : ℕ) :
    Fr M a (b.set d v) := by
  refine ⟨fun i hi => ?_, h.2⟩
  rw [set_w, if_neg (by rintro rfl; exact hi hd)]; exact h.1 i hi
theorem Bd.set {a : St} (h : Bd W a) (d : Wd) {v : ℕ} (hv : v < 2 ^ W) : Bd W (a.set d v) := by
  intro i; rw [set_w]; split_ifs
  · exact hv
  · exact h i
theorem flag_lt {u W : ℕ} (h : u < 2 ^ W) : (if u = 0 then 0 else 1) < 2 ^ W := by
  split_ifs <;> omega
theorem dec_mod' {W v : ℕ} (h1 : 1 ≤ v) (h2 : v < 2 ^ W) : (v + (2 ^ W - 1)) % 2 ^ W = v - 1 := by
  have hp : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  rw [show v + (2 ^ W - 1) = (v - 1) + 2 ^ W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
def cloop (c f : Wd) (P : Prog) : Prog := .loop f (.seq P (ops [.dec c, .nez f c]))
def forK (c f k : Wd) (P : Prog) : Prog := .seq (ops [.copy c k, .nez f c]) (cloop c f P)
theorem cloop_run (c f : Wd) (hcf : c ≠ f) (P : Prog) (K : ℕ) (hK : K < 2 ^ W)
    (Inv : ℕ → St → Prop) (cb : ℕ)
    (hc : ∀ t st v, v < 2 ^ W → Inv t st → Inv t (st.set c v))
    (hf : ∀ t st v, v < 2 ^ W → Inv t st → Inv t (st.set f v))
    (hP : ∀ t < K, ∀ st, Inv t st → st.w c = K - t →
      ∃ st' cc, Run x W S P st st' cc ∧ Inv (t + 1) st' ∧ st'.w c = K - t ∧ cc ≤ cb) :
    ∀ st, Inv 0 st → st.w c = K → st.w f = (if K = 0 then 0 else 1) →
      ∃ st' cc, Run x W S (cloop c f P) st st' cc ∧ Inv K st' ∧
        cc ≤ (K + 1) * (cb + 3 * opCost W S) := by
  intro st0 h0 hc0 hf0
  have hl := run_loop (x := x) (W := W) (S := S) f (.seq P (ops [.dec c, .nez f c]))
    (fun st => ∃ t ≤ K, Inv t st ∧ st.w c = K - t ∧ st.w f = (if K - t = 0 then 0 else 1))
    (fun st => st.w c) (cb + 2 * opCost W S) (by
      rintro st ⟨t, ht, hi, hcw, hfw⟩ hb
      have htK : t < K := by
        by_contra hh; rw [hfw, if_pos (by omega)] at hb; simp at hb
      obtain ⟨st1, c1, r1, hi1, hc1, hcc⟩ := hP t htK st hi hcw
      have r2 := run_ops2 (x := x) (W := W) (S := S) [.dec c, .nez f c]
        (by simp [NoStk]) (by simp) st1
      refine ⟨_, _, Run.seq r1 r2, ⟨t + 1, htK, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [applyAll, Op.apply]
        refine hf _ _ _ (flag_lt ?_) (hc _ _ _ (Nat.mod_lt _ (by positivity)) hi1)
        simp only [set_w, if_true]; exact Nat.mod_lt _ (by positivity)
      · simp only [applyAll, Op.apply, set_w, if_neg hcf, if_true, hc1]
        rw [dec_mod' (by omega) (by omega)]; omega
      · simp only [applyAll, Op.apply, set_w, if_neg hcf, if_true, hc1]
        rw [dec_mod' (by omega) (by omega)]
        split_ifs <;> omega
      · simp only [applyAll, Op.apply, set_w, if_neg hcf, if_true, hc1]
        rw [dec_mod' (by omega) (by omega)]; omega
      · simp; omega)
    st0 ⟨0, Nat.zero_le _, h0, by omega, by simpa using hf0⟩
  obtain ⟨st', cc, r, ⟨t, ht, hi, hcw, hfw⟩, hb, hcc⟩ := hl
  have htK : t = K := by
    by_contra hh; rw [hfw, if_neg (by omega)] at hb; simp at hb
  subst htK
  refine ⟨st', cc, r, hi, ?_⟩
  rw [hc0] at hcc
  have := ctl_le (W := W) (S := S)
  calc cc ≤ (t + 1) * (cb + 2 * opCost W S + ctlCost) := hcc
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
theorem forK_run (c f k : Wd) (hcf : c ≠ f) (hfk : f ≠ k) (P : Prog)
    (Inv : ℕ → St → Prop) (cb : ℕ)
    (hc : ∀ t st v, v < 2 ^ W → Inv t st → Inv t (st.set c v))
    (hf : ∀ t st v, v < 2 ^ W → Inv t st → Inv t (st.set f v))
    (st0 : St) (hK : st0.w k < 2 ^ W)
    (hP : ∀ t < st0.w k, ∀ st, Inv t st → st.w c = st0.w k - t →
      ∃ st' cc, Run x W S P st st' cc ∧ Inv (t + 1) st' ∧ st'.w c = st0.w k - t ∧ cc ≤ cb)
    (h0 : Inv 0 st0) :
    ∃ st' cc, Run x W S (forK c f k P) st0 st' cc ∧ Inv (st0.w k) st' ∧
      cc ≤ (st0.w k + 2) * (cb + 3 * opCost W S) := by
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.copy c k, .nez f c] (by simp [NoStk]) (by simp) st0
  obtain ⟨st', cc, r2, hi, hcc⟩ := cloop_run (x := x) (W := W) (S := S) c f hcf P (st0.w k) hK
    Inv cb hc hf hP (applyAll x W [.copy c k, .nez f c] st0)
    (by
      simp only [applyAll, Op.apply]
      exact hf _ _ _ (flag_lt (by simpa using hK)) (hc _ _ _ hK h0))
    (by simp [applyAll, Op.apply, hcf, Ne.symm hfk])
    (by simp [applyAll, Op.apply, hcf, Ne.symm hfk])
  refine ⟨st', _, Run.seq r1 r2, hi, ?_⟩
  simp only [List.length_cons, List.length_nil] at hcc ⊢
  nlinarith
def shrK (d a k : Wd) : Prog := .seq (ops [.copy 100 k, .copy d a, .nez 101 100])
  (cloop 100 101 (ops [.shr d d]))
def shlK (d a k : Wd) : Prog := .seq (ops [.copy 102 k, .copy d a, .nez 103 102])
  (cloop 102 103 (ops [.shl d d]))
def mulK (d a k : Wd) : Prog := .seq (ops [.copy 106 a, .zero d]) (forK 104 105 k (ops [.add d d 106]))
theorem shrK_spec (d a k : Wd) (hd : d ≠ 100 ∧ d ≠ 101) (ha : a ≠ 100 ∧ a ≠ 101)
    (st : St) (hb : Bd W st) :
    ∃ st' c, Run x W S (shrK d a k) st st' c ∧ st'.w d = st.w a / 2 ^ st.w k ∧
      Fr (fun i => i = d ∨ i = 100 ∨ i = 101) st st' ∧ Bd W st' ∧
      c ≤ (st.w k + 2) * (5 * opCost W S) := by
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.copy 100 k, .copy d a, .nez 101 100]
    (by simp [NoStk]) (by simp) st
  set s1 := applyAll x W [.copy 100 k, .copy d a, .nez 101 100] st with hs1
  have e100 : s1.w 100 = st.w k := by simp [hs1, applyAll, Op.apply, Ne.symm hd.1]
  have ed : s1.w d = st.w a := by simp [hs1, applyAll, Op.apply, hd.2, ha.1]
  have e101 : s1.w 101 = if st.w k = 0 then 0 else 1 := by
    simp [hs1, applyAll, Op.apply, Ne.symm hd.1, Ne.symm hd.2]
  have fr1 : Fr (fun i => i = d ∨ i = 100 ∨ i = 101) st s1 := by
    refine ⟨fun i hi => ?_, rfl, rfl, rfl, rfl⟩
    push Not at hi
    simp [hs1, applyAll, Op.apply, hi.1, hi.2.1, hi.2.2]
  have bd1 : Bd W s1 := by
    simp only [hs1, applyAll, Op.apply]
    refine Bd.set (Bd.set (Bd.set hb _ (hb k)) _ ?_) _ (flag_lt ?_)
    · simp only [set_w]; split_ifs <;> exact hb _
    · simp only [set_w]; split_ifs <;> exact hb _
  obtain ⟨st', cc, r2, ⟨hdv, hfr, hbd⟩, hcc⟩ := cloop_run (x := x) (W := W) (S := S) 100 101
    (by decide) (ops [.shr d d]) (st.w k) (hb k)
    (fun t s => s.w d = st.w a / 2 ^ t ∧ Fr (fun i => i = d ∨ i = 100 ∨ i = 101) st s ∧ Bd W s)
    (opCost W S)
    (by
      rintro t s v hv ⟨h1, h2, h3⟩
      exact ⟨by rw [set_w, if_neg hd.1]; exact h1, h2.set _ (by simp) v, h3.set _ hv⟩)
    (by
      rintro t s v hv ⟨h1, h2, h3⟩
      exact ⟨by rw [set_w, if_neg hd.2]; exact h1, h2.set _ (by simp) v, h3.set _ hv⟩)
    (by
      rintro t ht s ⟨h1, h2, h3⟩ hc
      have r := run_ops2 (x := x) (W := W) (S := S) [.shr d d] (by simp [NoStk]) (by simp) s
      refine ⟨_, _, r, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [applyAll, Op.apply, h1, Nat.div_div_eq_div_mul, pow_succ]
      · simp only [applyAll, Op.apply]; exact h2.set _ (by simp) _
      · simp only [applyAll, Op.apply]
        exact h3.set _ (lt_of_le_of_lt (Nat.div_le_self _ _) (h3 d))
      · simp [applyAll, Op.apply, Ne.symm hd.1, hc]
      · simp)
    s1 ⟨by rw [ed]; simp, fr1, bd1⟩ e100 e101
  refine ⟨st', _, Run.seq r1 r2, hdv, hfr, hbd, ?_⟩
  simp only [List.length_cons, List.length_nil] at hcc ⊢
  nlinarith
theorem shl_iter (A t W : ℕ) : (2 * (A * 2 ^ t % 2 ^ W)) % 2 ^ W = A * 2 ^ (t + 1) % 2 ^ W := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]; ring_nf
theorem shlK_spec (d a k : Wd) (hd : d ≠ 102 ∧ d ≠ 103) (ha : a ≠ 102 ∧ a ≠ 103)
    (st : St) (hb : Bd W st) :
    ∃ st' c, Run x W S (shlK d a k) st st' c ∧ st'.w d = st.w a * 2 ^ st.w k % 2 ^ W ∧
      Fr (fun i => i = d ∨ i = 102 ∨ i = 103) st st' ∧ Bd W st' ∧
      c ≤ (st.w k + 2) * (5 * opCost W S) := by
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.copy 102 k, .copy d a, .nez 103 102]
    (by simp [NoStk]) (by simp) st
  set s1 := applyAll x W [.copy 102 k, .copy d a, .nez 103 102] st with hs1
  have e102 : s1.w 102 = st.w k := by simp [hs1, applyAll, Op.apply, Ne.symm hd.1]
  have ed : s1.w d = st.w a := by simp [hs1, applyAll, Op.apply, hd.2, ha.1]
  have e103 : s1.w 103 = if st.w k = 0 then 0 else 1 := by
    simp [hs1, applyAll, Op.apply, Ne.symm hd.1, Ne.symm hd.2]
  have fr1 : Fr (fun i => i = d ∨ i = 102 ∨ i = 103) st s1 := by
    refine ⟨fun i hi => ?_, rfl, rfl, rfl, rfl⟩
    push Not at hi
    simp [hs1, applyAll, Op.apply, hi.1, hi.2.1, hi.2.2]
  have bd1 : Bd W s1 := by
    simp only [hs1, applyAll, Op.apply]
    refine Bd.set (Bd.set (Bd.set hb _ (hb k)) _ ?_) _ (flag_lt ?_)
    · simp only [set_w]; split_ifs <;> exact hb _
    · simp only [set_w]; split_ifs <;> exact hb _
  obtain ⟨st', cc, r2, ⟨hdv, hfr, hbd⟩, hcc⟩ := cloop_run (x := x) (W := W) (S := S) 102 103
    (by decide) (ops [.shl d d]) (st.w k) (hb k)
    (fun t s => s.w d = st.w a * 2 ^ t % 2 ^ W ∧
      Fr (fun i => i = d ∨ i = 102 ∨ i = 103) st s ∧ Bd W s)
    (opCost W S)
    (by
      rintro t s v hv ⟨h1, h2, h3⟩
      exact ⟨by rw [set_w, if_neg hd.1]; exact h1, h2.set _ (by simp) v, h3.set _ hv⟩)
    (by
      rintro t s v hv ⟨h1, h2, h3⟩
      exact ⟨by rw [set_w, if_neg hd.2]; exact h1, h2.set _ (by simp) v, h3.set _ hv⟩)
    (by
      rintro t ht s ⟨h1, h2, h3⟩ hc
      have r := run_ops2 (x := x) (W := W) (S := S) [.shl d d] (by simp [NoStk]) (by simp) s
      refine ⟨_, _, r, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [applyAll, Op.apply, set_w, if_true, h1]; exact shl_iter _ _ _
      · simp only [applyAll, Op.apply]; exact h2.set _ (by simp) _
      · simp only [applyAll, Op.apply]
        exact h3.set _ (Nat.mod_lt _ (by positivity))
      · simp [applyAll, Op.apply, Ne.symm hd.1, hc]
      · simp)
    s1 ⟨by rw [ed]; simp [Nat.mod_eq_of_lt (hb a)], fr1, bd1⟩ e102 e103
  refine ⟨st', _, Run.seq r1 r2, hdv, hfr, hbd, ?_⟩
  simp only [List.length_cons, List.length_nil] at hcc ⊢
  nlinarith
theorem mulK_spec (d a k : Wd) (hd : d ≠ 104 ∧ d ≠ 105 ∧ d ≠ 106 ∧ d ≠ k) (ha : a ≠ 104 ∧ a ≠ 105)
    (hk : k ≠ 104 ∧ k ≠ 105 ∧ k ≠ 106)
    (st : St) (hb : Bd W st) :
    ∃ st' c, Run x W S (mulK d a k) st st' c ∧ st'.w d = st.w a * st.w k % 2 ^ W ∧
      Fr (fun i => i = d ∨ i = 104 ∨ i = 105 ∨ i = 106) st st' ∧ Bd W st' ∧
      c ≤ (st.w k + 3) * (5 * opCost W S) := by
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.copy 106 a, .zero d] (by simp [NoStk]) (by simp) st
  set s1 := applyAll x W [.copy 106 a, .zero d] st with hs1
  have e106 : s1.w 106 = st.w a := by simp [hs1, applyAll, Op.apply, Ne.symm hd.2.2.1]
  have ed : s1.w d = 0 := by simp [hs1, applyAll, Op.apply]
  have ek : s1.w k = st.w k := by simp [hs1, applyAll, Op.apply, Ne.symm hd.2.2.2, hk.2.2]
  have fr1 : Fr (fun i => i = d ∨ i = 104 ∨ i = 105 ∨ i = 106) st s1 := by
    refine ⟨fun i hi => ?_, rfl, rfl, rfl, rfl⟩
    push Not at hi
    simp [hs1, applyAll, Op.apply, hi.1, hi.2.1, hi.2.2]
  have bd1 : Bd W s1 := by
    simp only [hs1, applyAll, Op.apply]
    exact (hb.set _ (hb a)).set _ (by positivity)
  obtain ⟨st', cc, r2, ⟨hdv, h106, hfr, hbd⟩, hcc⟩ := forK_run (x := x) (W := W) (S := S)
    104 105 k (by decide) (Ne.symm hk.2.1) (ops [.add d d 106])
    (fun t s => s.w d = st.w a * t % 2 ^ W ∧ s.w 106 = st.w a ∧
      Fr (fun i => i = d ∨ i = 104 ∨ i = 105 ∨ i = 106) st s ∧ Bd W s)
    (opCost W S)
    (by
      rintro t s v hv ⟨h1, h1', h2, h3⟩
      exact ⟨by rw [set_w, if_neg hd.1]; exact h1, by rw [set_w, if_neg (by decide)]; exact h1',
        h2.set _ (by simp) v, h3.set _ hv⟩)
    (by
      rintro t s v hv ⟨h1, h1', h2, h3⟩
      exact ⟨by rw [set_w, if_neg hd.2.1]; exact h1, by rw [set_w, if_neg (by decide)]; exact h1',
        h2.set _ (by simp) v, h3.set _ hv⟩)
    s1 (by rw [ek]; exact hb k)
    (by
      rintro t ht s ⟨h1, h1', h2, h3⟩ hc
      have r := run_ops2 (x := x) (W := W) (S := S) [.add d d 106] (by simp [NoStk]) (by simp) s
      refine ⟨_, _, r, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [applyAll, Op.apply, set_w, if_true, h1, h1']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, mul_add, mul_one]
      · simp only [applyAll, Op.apply, set_w, if_neg (Ne.symm hd.2.2.1)]; exact h1'
      · simp only [applyAll, Op.apply]; exact h2.set _ (by simp) _
      · simp only [applyAll, Op.apply]
        exact h3.set _ (Nat.mod_lt _ (by positivity))
      · simp only [applyAll, Op.apply, set_w, if_neg (Ne.symm hd.1)]; exact hc
      · simp)
    ⟨by rw [ed]; simp, e106, fr1, bd1⟩
  rw [ek] at hdv hcc
  refine ⟨st', _, Run.seq r1 r2, hdv, hfr, hbd, ?_⟩
  simp only [List.length_cons, List.length_nil] at hcc ⊢
  nlinarith
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
theorem rdBits_zero (l : List Bool) (a : ℕ) : rdBits l a 0 = 0 := by simp [rdBits]
theorem rdBits_succ (l : List Bool) (a K : ℕ) :
    rdBits l a (K + 1) = rdBits l a K + (l.getD (a + K) false).toNat * 2 ^ K := by
  simp [rdBits, Finset.sum_range_succ]
theorem rdBits_lt (l : List Bool) (a K : ℕ) : rdBits l a K < 2 ^ K := by
  induction K with
  | zero => simp [rdBits_zero]
  | succ K ih =>
    rw [rdBits_succ, pow_succ]
    have : (l.getD (a + K) false).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem rdBits_testBit (l : List Bool) (a K t : ℕ) :
    (rdBits l a K).testBit t = (decide (t < K) && l.getD (a + t) false) := by
  induction K with
  | zero => simp [rdBits_zero]
  | succ K ih =>
    rw [rdBits_succ, mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (rdBits_lt l a K)]
    split_ifs with h
    · rw [ih]; simp [h, show t < K + 1 by omega]
    · rcases Nat.lt_or_ge t (K + 1) with h2 | h2
      · have : t = K := by omega
        subst this
        cases l.getD (a + t) false <;> simp
      · have h3 : t - K ≠ 0 := by omega
        cases hb : l.getD (a + K) false <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem rdBits_eq_of (l : List Bool) (a K v s : ℕ)
    (h : ∀ t < K, l.getD (a + t) false = v.testBit (s + t)) :
    rdBits l a K = v / 2 ^ s % 2 ^ K := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rdBits_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < K
  · rw [h t ht]; simp [ht, Nat.add_comm]
  · simp [ht]
theorem rdBits_and_mask (l : List Bool) (a K r : ℕ) (hr : r ≤ K) :
    rdBits l a K &&& (2 ^ r - 1) = rdBits l a r := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, rdBits_testBit, rdBits_testBit]
  by_cases ht : t < r
  · simp [ht, show t < K by omega]
  · simp [ht]
theorem natBits_getD (L v j : ℕ) :
    (natBits L v).getD j false = (decide (j < L) && v.testBit j) := by
  unfold natBits
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < L
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]
theorem natBits_length (L v : ℕ) : (natBits L v).length = L := by simp [natBits]
theorem flatMap_natBits_getD (b : ℕ) (keys : List ℕ) (e j : ℕ) (he : e < keys.length)
    (hj : j < b) :
    (keys.flatMap (natBits b)).getD (e * b + j) false = (keys.getD e 0).testBit j := by
  induction keys generalizing e with
  | nil => simp at he
  | cons k ks ih =>
    rw [List.flatMap_cons]
    cases e with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [natBits_length]; omega), natBits_getD]
      simp [hj]
    | succ e =>
      rw [List.getD_append_right _ _ _ _ (by rw [natBits_length]; nlinarith), natBits_length,
        show (e + 1) * b + j - b = e * b + j by rw [Nat.succ_mul]; omega]
      simp only [List.getD_cons_succ]
      exact ih e (by simpa using he)
def hdr (L n b : ℕ) : List Bool :=
  List.replicate L true ++ [false] ++ natBits L n ++ natBits L b
theorem hdr_length (L n b : ℕ) : (hdr L n b).length = 3 * L + 1 := by
  simp [hdr, natBits_length]; omega
theorem encodeKeys_eq (n b : ℕ) (keys : List ℕ) :
    encodeKeys n b keys = hdr (Nat.log 2 (n + b) + 1) n b ++ keys.flatMap (natBits b) := rfl
theorem encodeKeys_key (n b : ℕ) (keys : List ℕ) (e j : ℕ) (he : e < keys.length) (hj : j < b) :
    (encodeKeys n b keys).getD (3 * (Nat.log 2 (n + b) + 1) + 1 + e * b + j) false =
      (keys.getD e 0).testBit j := by
  rw [encodeKeys_eq, List.getD_append_right _ _ _ _ (by rw [hdr_length]; omega), hdr_length,
    show 3 * (Nat.log 2 (n + b) + 1) + 1 + e * b + j - (3 * (Nat.log 2 (n + b) + 1) + 1) =
      e * b + j by omega]
  exact flatMap_natBits_getD b keys e j he hj
theorem hdr_n (L n b j : ℕ) (hj : j < L) : (hdr L n b).getD (L + 1 + j) false = n.testBit j := by
  unfold hdr
  have e : (List.replicate L true ++ [false]).length = L + 1 := by simp
  rw [List.getD_append _ _ _ _ (by simp [natBits_length]; omega),
    List.getD_append_right _ _ _ _ (by omega), e, Nat.add_sub_cancel_left, natBits_getD]
  simp [hj]
theorem hdr_b (L n b j : ℕ) (hj : j < L) : (hdr L n b).getD (2 * L + 1 + j) false = b.testBit j := by
  unfold hdr
  have e : (List.replicate L true ++ [false] ++ natBits L n).length = 2 * L + 1 := by
    simp [natBits_length]; omega
  rw [List.getD_append_right _ _ _ _ (by omega), e, Nat.add_sub_cancel_left, natBits_getD]
  simp [hj]
theorem encodeKeys_n (n b : ℕ) (keys : List ℕ) (j : ℕ) (hj : j < Nat.log 2 (n + b) + 1) :
    (encodeKeys n b keys).getD (Nat.log 2 (n + b) + 1 + 1 + j) false = n.testBit j := by
  rw [encodeKeys_eq, List.getD_append _ _ _ _ (by rw [hdr_length]; omega)]
  exact hdr_n _ _ _ _ hj
theorem encodeKeys_b (n b : ℕ) (keys : List ℕ) (j : ℕ) (hj : j < Nat.log 2 (n + b) + 1) :
    (encodeKeys n b keys).getD (2 * (Nat.log 2 (n + b) + 1) + 1 + j) false = b.testBit j := by
  rw [encodeKeys_eq, List.getD_append _ _ _ _ (by rw [hdr_length]; omega)]
  exact hdr_b _ _ _ _ hj
theorem rdBits_key (n b : ℕ) (keys : List ℕ) (e s K : ℕ) (he : e < keys.length) (hs : s + K ≤ b) :
    rdBits (encodeKeys n b keys) (3 * (Nat.log 2 (n + b) + 1) + 1 + e * b + s) K =
      keys.getD e 0 / 2 ^ s % 2 ^ K := by
  apply rdBits_eq_of
  intro t ht
  rw [show 3 * (Nat.log 2 (n + b) + 1) + 1 + e * b + s + t =
    3 * (Nat.log 2 (n + b) + 1) + 1 + e * b + (s + t) by omega]
  exact encodeKeys_key n b keys e (s + t) he (by omega)
def enc (f : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ f * enc f l
def Fits (f : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, a < 2 ^ f
theorem enc_lt (f : ℕ) (l : List ℕ) (h : Fits f l) : enc f l < 2 ^ (f * l.length) := by
  induction l with
  | nil => simp [enc]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun c hc => h c (by simp [hc]))
    simp only [enc, List.length_cons, Nat.mul_succ, pow_add]
    have : enc f l + 1 ≤ 2 ^ (f * l.length) := hl
    nlinarith [Nat.one_le_two_pow (n := f)]
theorem enc_append (f : ℕ) (l1 l2 : List ℕ) :
    enc f (l1 ++ l2) = enc f l1 + 2 ^ (f * l1.length) * enc f l2 := by
  induction l1 with
  | nil => simp [enc]
  | cons a l ih => simp only [List.cons_append, enc, ih, List.length_cons, Nat.mul_succ, pow_add]; ring
theorem enc_mod_div (f : ℕ) (l : List ℕ) (h : Fits f l) (i : ℕ) (hi : i ≤ l.length) :
    enc f l % 2 ^ (f * i) = enc f (l.take i) ∧ enc f l / 2 ^ (f * i) = enc f (l.drop i) := by
  have e := enc_append f (l.take i) (l.drop i)
  rw [List.take_append_drop, List.length_take, min_eq_left hi] at e
  have hlt : enc f (l.take i) < 2 ^ (f * i) := by
    have := enc_lt f (l.take i) (fun a ha => h a (List.mem_of_mem_take ha))
    rwa [List.length_take, min_eq_left hi] at this
  rw [e]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
theorem enc_field (f : ℕ) (l : List ℕ) (h : Fits f l) (i : ℕ) (hi : i < l.length) :
    enc f l / 2 ^ (f * i) &&& (2 ^ f - 1) = l.getD i 0 := by
  rw [(enc_mod_div f l h i hi.le).2, Nat.and_two_pow_sub_one_eq_mod]
  have hd : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))]
  simp [List.getD_eq_getElem?_getD, hi]
def insAt (l : List ℕ) (p m : ℕ) : List ℕ := l.take p ++ m :: l.drop p
theorem enc_insAt (f : ℕ) (l : List ℕ) (h : Fits f l) (p m : ℕ) (hp : p ≤ l.length) :
    enc f (insAt l p m) = enc f l % 2 ^ (f * p) + m * 2 ^ (f * p) +
      enc f l / 2 ^ (f * p) * 2 ^ (f * p + f) := by
  obtain ⟨h1, h2⟩ := enc_mod_div f l h p hp
  rw [insAt, enc_append, h1, h2, List.length_take, min_eq_left hp, enc, pow_add]; ring
theorem lt_chunk {s A B X Y : ℕ} (hA : A < 2 ^ s) (hB : B < 2 ^ s) :
    A + 2 ^ s * X < B + 2 ^ s * Y ↔ X < Y ∨ (X = Y ∧ A < B) := by
  have hp : 0 < 2 ^ s := by positivity
  constructor
  · intro h
    rcases lt_trichotomy X Y with hxy | rfl | hxy
    · exact Or.inl hxy
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : 2 ^ s * (Y + 1) ≤ 2 ^ s * X := Nat.mul_le_mul_left _ hxy
      nlinarith
  · rintro (h | ⟨rfl, h⟩)
    · have : 2 ^ s * (X + 1) ≤ 2 ^ s * Y := Nat.mul_le_mul_left _ h
      nlinarith
    · omega
theorem mod_split (v s K : ℕ) : v % 2 ^ (s + K) = v % 2 ^ s + 2 ^ s * (v / 2 ^ s % 2 ^ K) := by
  rw [pow_add, Nat.mod_mul]
theorem cmp_step (u v s K : ℕ) :
    decide (u % 2 ^ (s + K) < v % 2 ^ (s + K)) =
      (decide (u / 2 ^ s % 2 ^ K < v / 2 ^ s % 2 ^ K) ||
        (!decide (v / 2 ^ s % 2 ^ K < u / 2 ^ s % 2 ^ K) && decide (u % 2 ^ s < v % 2 ^ s))) := by
  have key := lt_chunk (s := s) (A := u % 2 ^ s) (B := v % 2 ^ s) (X := u / 2 ^ s % 2 ^ K)
    (Y := v / 2 ^ s % 2 ^ K) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  rw [← mod_split, ← mod_split] at key
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [key]
  constructor <;> intro h <;> omega
theorem band01 (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : ℕ) &&& (if Q then 1 else 0 : ℕ)) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
theorem bor01 (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : ℕ) ||| (if Q then 1 else 0 : ℕ)) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
theorem eqz01 (P : Prop) [Decidable P] :
    (if (if P then 1 else 0 : ℕ) = 0 then 1 else 0 : ℕ) = if ¬ P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]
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
theorem wrBits_xor_getD (l : List Bool) (a K X p : ℕ) :
    (wrBits l a K (rdBits l a K ^^^ X)).getD p false =
      xor (l.getD p false) (decide (p < l.length) && decide (a ≤ p ∧ p < a + K) &&
        X.testBit (p - a)) := by
  rw [wrBits_getD]
  by_cases h1 : p < l.length
  · by_cases h2 : a ≤ p ∧ p < a + K
    · simp [h1, h2, Nat.testBit_xor, rdBits_testBit,
        show p - a < K by omega, show a + (p - a) = p by omega]
    · simp [h1, h2]
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ p)]
theorem xorPrefix_length (o z : List Bool) (h : o.length ≤ z.length) :
    (xorPrefix o z).length = z.length := by
  induction o generalizing z with
  | nil => simp [xorPrefix]
  | cons a o ih =>
    cases z with
    | nil => simp at h
    | cons t z => simp [xorPrefix, ih z (by simpa using h)]
theorem xorPrefix_getD (o z : List Bool) (h : o.length ≤ z.length) (p : ℕ) :
    (xorPrefix o z).getD p false = xor (z.getD p false) (o.getD p false) := by
  induction o generalizing z p with
  | nil => simp [xorPrefix]
  | cons a o ih =>
    cases z with
    | nil => simp at h
    | cons t z =>
      cases p with
      | zero => simp [xorPrefix]
      | succ p => simp only [xorPrefix, List.getD_cons_succ]; exact ih z (by simpa using h) p
theorem list_ext_getD (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (h : ∀ p, l1.getD p false = l2.getD p false) : l1 = l2 := by
  apply List.ext_getElem hl
  intro p h1 h2
  have := h p
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this
theorem range_map_getD (keys : List ℕ) :
    (List.range keys.length).map (fun i => keys.getD i 0) = keys := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]
theorem sorted_map_eq (keys ℓ : List ℕ) (hp : ℓ.Perm (List.range keys.length))
    (hs : ℓ.Pairwise (fun i j => keys.getD i 0 ≤ keys.getD j 0)) :
    ℓ.map (fun i => keys.getD i 0) = keys.insertionSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_map.mpr hs
  · exact List.pairwise_insertionSort _ _
  · exact ((hp.map _).trans (by rw [range_map_getD])).trans (List.perm_insertionSort _ _).symm
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S
variable {x : List Bool} {W S : ℕ}
def dst : Op → Option Wd
  | .zero d | .inc d | .dec d | .add d _ _ | .sub d _ _ | .copy d _ | .shl d _ | .shr d _
  | .band d _ _ | .bor d _ _ | .bxor d _ _ | .lt d _ _ | .eqz d _ | .nez d _ | .getIA d
  | .getDA d | .readIn d | .readD d | .pop d | .loadIn d | .loadD d => some d
  | _ => none
theorem apply_w_of_ne (o : Op) (st : St) (i : Wd) (h : dst o ≠ some i) :
    (o.apply x W st).w i = st.w i := by
  cases o <;> simp_all [dst, Op.apply, set_w] <;> intro e <;> exact absurd e.symm h
def WritesIn (M : Wd → Prop) (os : List Op) : Prop := ∀ o ∈ os, ∀ i, dst o = some i → M i
theorem applyAll_keep (M : Wd → Prop) (os : List Op) (h : WritesIn M os) (st : St) :
    Keep M st (applyAll x W os st) := by
  induction os generalizing st with
  | nil => exact Keep.refl _ _
  | cons o os ih =>
    simp only [applyAll]
    refine Keep.trans (fun i hi => apply_w_of_ne o st i (fun e => hi (h o (by simp) i e)))
      (ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) _)
def Pure : Op → Prop
  | .setIA _ | .incIA | .setDA _ | .incDA | .writeD _ | .push _ | .pop _ | .storeD _ => False
  | _ => True
theorem applyAll_pure (os : List Op) (h : ∀ o ∈ os, Pure o) (st : St) :
    (applyAll x W os st).ia = st.ia ∧ (applyAll x W os st).da = st.da ∧
      (applyAll x W os st).dirty = st.dirty ∧ (applyAll x W os st).stk = st.stk := by
  induction os generalizing st with
  | nil => simp [applyAll]
  | cons o os ih =>
    simp only [applyAll]
    obtain ⟨a, b, c, d⟩ := ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) (o.apply x W st)
    have ho := h o (by simp)
    rw [a, b, c, d]
    cases o <;> simp_all [Pure, Op.apply]
theorem applyAll_fr (M : Wd → Prop) (os : List Op) (h : WritesIn M os) (hp : ∀ o ∈ os, Pure o)
    (st : St) : Fr M st (applyAll x W os st) :=
  ⟨applyAll_keep M os h st, applyAll_pure os hp st⟩
def BdA (W : ℕ) (st : St) : Prop := Bd W st ∧ st.ia < 2 ^ W ∧ st.da < 2 ^ W
theorem apply_bdA (hW : 1 ≤ W) (o : Op) (ho : NoStk o) (st : St) (h : BdA W st) :
    BdA W (o.apply x W st) := by
  obtain ⟨hb, hia, hda⟩ := h
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hm : ∀ v, v % 2 ^ W < 2 ^ W := fun v => Nat.mod_lt _ (by positivity)
  cases o <;> simp only [Op.apply, BdA, NoStk] at ho ⊢
  all_goals first
    | exact ⟨hb.set _ (hm _), hia, hda⟩
    | exact ⟨hb.set _ (by positivity), hia, hda⟩
    | exact ⟨hb.set _ (by split_ifs <;> omega), hia, hda⟩
    | exact ⟨hb.set _ (hb _), hia, hda⟩
    | exact ⟨hb.set _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hb _)), hia, hda⟩
    | exact ⟨hb.set _ (lt_of_le_of_lt Nat.and_le_left (hb _)), hia, hda⟩
    | exact ⟨hb.set _ (Nat.or_lt_two_pow (hb _) (hb _)), hia, hda⟩
    | exact ⟨hb.set _ (Nat.xor_lt_two_pow (hb _) (hb _)), hia, hda⟩
    | exact ⟨hb.set _ hia, hia, hda⟩
    | exact ⟨hb.set _ hda, hia, hda⟩
    | exact ⟨hb.set _ (rdBits_lt _ _ _), hia, hda⟩
    | exact ⟨hb, hb _, hda⟩
    | exact ⟨hb, hm _, hda⟩
    | exact ⟨hb, hia, hb _⟩
    | exact ⟨hb, hia, hm _⟩
    | exact ⟨hb, hia, hda⟩
    | exact ⟨fun i => hb i, hia, hda⟩
theorem applyAll_bdA (hW : 1 ≤ W) (os : List Op) (h : ∀ o ∈ os, NoStk o) (st : St)
    (hb : BdA W st) : BdA W (applyAll x W os st) := by
  induction os generalizing st with
  | nil => simpa [applyAll] using hb
  | cons o os ih =>
    simp only [applyAll]
    exact ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) _
      (apply_bdA hW o (h o (by simp)) st hb)
theorem BdA.of_fr {M : Wd → Prop} {a b : St} (h : BdA W a) (hf : Fr M a b) (hb : Bd W b) :
    BdA W b := ⟨hb, hf.2.1 ▸ h.2.1, hf.2.2.1 ▸ h.2.2⟩
end CS494S.RL
namespace CS494S.RL
open CS494S
variable {x : List Bool} {W S : ℕ}
def Safe : Op → Prop
  | .getIA _ | .getDA _ | .push _ | .pop _ => False
  | _ => True
theorem apply_bd (h1 : 1 < 2 ^ W) (o : Op) (ho : Safe o) (st : St) (hb : Bd W st) :
    Bd W (o.apply x W st) := by
  have hm : ∀ v, v % 2 ^ W < 2 ^ W := fun v => Nat.mod_lt _ (by positivity)
  cases o <;> simp only [Op.apply, Safe] at ho ⊢
  all_goals first
    | exact hb.set _ (hm _)
    | exact hb.set _ (by positivity)
    | exact hb.set _ (by split_ifs <;> omega)
    | exact hb.set _ (hb _)
    | exact hb.set _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hb _))
    | exact hb.set _ (lt_of_le_of_lt Nat.and_le_left (hb _))
    | exact hb.set _ (Nat.or_lt_two_pow (hb _) (hb _))
    | exact hb.set _ (Nat.xor_lt_two_pow (hb _) (hb _))
    | exact hb.set _ (rdBits_lt _ _ _)
    | exact hb
theorem applyAll_bd (h1 : 1 < 2 ^ W) (os : List Op) (h : ∀ o ∈ os, Safe o) (st : St)
    (hb : Bd W st) : Bd W (applyAll x W os st) := by
  induction os generalizing st with
  | nil => simpa [applyAll] using hb
  | cons o os ih =>
    simp only [applyAll]
    exact ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) _
      (apply_bd h1 o (h o (by simp)) st hb)
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S
def sq : List Prog → Prog
  | [] => ops []
  | [p] => p
  | p :: ps => .seq p (sq ps)
def bitlen (d a : Wd) : Prog :=
  .seq (ops [.copy 107 a, .zero d, .nez 108 107])
    (.loop 108 (ops [.shr 107 107, .inc d, .nez 108 107]))
def setupP : Prog :=
  sq [ops [.getIA 0, .inc 5], shlK 6 5 0,
    ops [.dec 6, .add 3 0 0, .add 3 3 0, .inc 3, .incIA, .loadIn 1, .band 1 1 6, .add 7 0 0,
      .inc 7, .setIA 7, .loadIn 2, .band 2 2 6]]
def condLP : Prog :=
  sq [ops [.copy 16 0, .shl 16 16, .shl 16 16, .shl 16 16, .shl 16 16, .copy 17 1, .inc 17],
    bitlen 18 17, ops [.inc 18], mulK 19 17 18,
    ops [.copy 21 19, .shl 19 19, .add 19 19 21, .lt 20 16 19, .eqz 4 20]]
def divBody : List Op := [.sub 20 20 16, .inc 19, .lt 41 20 16, .eqz 109 41]
def preP : Prog :=
  sq [ops [.copy 16 0, .shl 16 16, .shl 16 16, .shl 16 16, .shl 16 16],
    bitlen 17 1,
    ops [.zero 41, .inc 41], shlK 18 41 17,
    ops [.dec 18, .zero 19, .copy 20 2, .lt 41 20 16, .eqz 109 41],
    .loop 109 (ops divBody),
    ops [.zero 41, .inc 41], shlK 21 41 20, ops [.dec 21]]
def addrP (d i : Wd) : Prog := .seq (mulK d 2 i) (ops [.add d d 3])
def getFP (d i : Wd) : Prog := sq [mulK 41 17 i, shrK d 22 41, ops [.band d d 18]]
def cmpBody : List Op :=
  [.setIA 32, .loadIn 34, .setIA 33, .loadIn 35, .lt 36 34 35, .lt 37 35 34, .eqz 37 37,
    .band 31 31 37, .bor 31 31 36, .add 32 32 16, .add 33 33 16]
def cmpLast : List Op :=
  [.setIA 32, .loadIn 34, .band 34 34 21, .setIA 33, .loadIn 35, .band 35 35 21, .lt 36 34 35,
    .lt 37 35 34, .eqz 37 37, .band 31 31 37, .bor 31 31 36]
def cmpP : Prog := sq [ops [.copy 32 26, .copy 33 30, .zero 31], forK 38 39 19 (ops cmpBody),
  ops cmpLast]
def probeP : Prog :=
  sq [ops [.add 28 24 25, .shr 28 28], getFP 29 28, addrP 30 29, cmpP,
    .ite 31 (ops [.copy 25 28]) (ops [.copy 24 28, .inc 24]), ops [.lt 27 24 25]]
def searchP : Prog := sq [ops [.zero 24, .copy 25 23, .lt 27 24 25], addrP 26 23, .loop 27 probeP]
def insP : Prog :=
  sq [mulK 41 17 24, ops [.zero 42, .inc 42], shlK 42 42 41, ops [.dec 42, .band 42 22 42],
    shrK 43 22 41, ops [.add 44 41 17], shlK 43 43 44, shlK 45 23 41,
    ops [.add 22 42 45, .add 22 22 43]]
def sortP : Prog :=
  .seq (ops [.zero 22, .zero 23, .lt 46 23 1]) (.loop 46 (sq [searchP, insP, ops [.inc 23, .lt 46 23 1]]))
def outBody : List Op :=
  [.setIA 32, .loadIn 34, .setDA 33, .loadD 35, .bxor 35 35 34, .storeD 35, .add 32 32 16,
    .add 33 33 16]
def outLast : List Op :=
  [.setIA 32, .loadIn 34, .band 34 34 21, .setDA 33, .loadD 35, .bxor 35 35 34, .storeD 35]
def rankP : Prog :=
  sq [getFP 29 23, addrP 32 29, ops [.copy 33 24], forK 38 39 19 (ops outBody), ops outLast,
    ops [.add 24 24 2, .inc 23, .lt 46 23 1]]
def outP : Prog := .seq (ops [.zero 23, .zero 24, .lt 46 23 1]) (.loop 46 rankP)
def progLP : Prog := sq [preP, sortP, outP]
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting
abbrev regL (n W : ℕ) : Prop := 3 * (n + 1) * (Nat.log 2 (n + 1) + 2) ≤ W
structure SCtx (n b L W : ℕ) (z : List Bool) (st : St) : Prop where
  w0 : st.w 0 = L
  w1 : st.w 1 = n
  w2 : st.w 2 = b
  w3 : st.w 3 = 3 * L + 1
  dirty : st.dirty = z
  stk : st.stk = []
  bound : ∀ i, st.w i < 2 ^ W
  ia_lt : st.ia < 2 ^ W
  da_lt : st.da < 2 ^ W
def WC : ℕ := 16
end CS494S
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
theorem log_lt_of_lt {A W : ℕ} (hA : A < 2 ^ W) (h1 : 1 ≤ A) : Nat.log 2 A < W := by
  have := Nat.pow_log_le_self 2 (by omega : A ≠ 0)
  by_contra h
  have : 2 ^ W ≤ 2 ^ Nat.log 2 A := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem bitlen_spec (d a : Wd) (hd : d ≠ 107 ∧ d ≠ 108) (ha : a ≠ 107 ∧ a ≠ 108)
    (st : St) (hb : Bd W st) (hA : 1 ≤ st.w a) :
    ∃ st' c, Run x W S (bitlen d a) st st' c ∧ st'.w d = Nat.log 2 (st.w a) + 1 ∧
      Fr (fun i => i = d ∨ i = 107 ∨ i = 108) st st' ∧ Bd W st' ∧
      c ≤ (Nat.log 2 (st.w a) + 3) * (5 * opCost W S) := by
  set A := st.w a with hAdef
  have hAW : A < 2 ^ W := hb a
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.copy 107 a, .zero d, .nez 108 107]
    (by simp [NoStk]) (by simp) st
  set s1 := applyAll x W [.copy 107 a, .zero d, .nez 108 107] st with hs1
  have e107 : s1.w 107 = A := by simp [hs1, applyAll, Op.apply, Ne.symm hd.1, hAdef]
  have ed : s1.w d = 0 := by simp [hs1, applyAll, Op.apply, hd.2]
  have e108 : s1.w 108 = 1 := by
    simp [hs1, applyAll, Op.apply, Ne.symm hd.1, Ne.symm hd.2]; omega
  have fr1 : Fr (fun i => i = d ∨ i = 107 ∨ i = 108) st s1 :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) st
  have bd1 : Bd W s1 := by
    simp only [hs1, applyAll, Op.apply]
    refine Bd.set (Bd.set (Bd.set hb _ hAW) _ (by positivity)) _ (flag_lt ?_)
    simp only [set_w]; split_ifs <;> first | positivity | exact hAW
  let Inv : St → Prop := fun s => s.w 107 = A / 2 ^ (s.w d) ∧
    s.w 108 = (if s.w 107 = 0 then 0 else 1) ∧ (s.w d = 0 ∨ 2 ^ (s.w d - 1) ≤ A) ∧
    Fr (fun i => i = d ∨ i = 107 ∨ i = 108) st s ∧ Bd W s
  have hl := run_loop (x := x) (W := W) (S := S) 108 (ops [.shr 107 107, .inc d, .nez 108 107])
    Inv (fun s => if s.w 107 = 0 then 0 else Nat.log 2 (s.w 107) + 1) (3 * opCost W S) (by
      rintro s ⟨h1, h2, h3, h4, h5⟩ hf
      have ht : s.w 107 ≠ 0 := by intro h; rw [h2, if_pos h] at hf; simp at hf
      have hle : 2 ^ (s.w d) ≤ A := by
        by_contra hc
        exact ht (by rw [h1]; exact Nat.div_eq_of_lt (by omega))
      have hdW : s.w d < W := by
        by_contra hc
        have : 2 ^ W ≤ 2 ^ (s.w d) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hWp : s.w d + 1 < 2 ^ W := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      have r := run_ops2 (x := x) (W := W) (S := S) [.shr 107 107, .inc d, .nez 108 107]
        (by simp [NoStk]) (by simp) s
      have v107 : (applyAll x W [.shr 107 107, .inc d, .nez 108 107] s).w 107 = s.w 107 / 2 := by
        simp [applyAll, Op.apply, Ne.symm hd.1]
      have vd : (applyAll x W [.shr 107 107, .inc d, .nez 108 107] s).w d = s.w d + 1 := by
        simp [applyAll, Op.apply, hd.1, hd.2, Nat.mod_eq_of_lt hWp]
      have v108 : (applyAll x W [.shr 107 107, .inc d, .nez 108 107] s).w 108 =
          if s.w 107 / 2 = 0 then 0 else 1 := by
        simp only [applyAll, Op.apply, set_w, if_true, if_neg (Ne.symm hd.1)]
      refine ⟨_, _, r, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [v107, vd, h1, Nat.div_div_eq_div_mul, pow_succ]
      · rw [v108, v107]
      · right; rw [vd]; simpa using hle
      · exact h4.trans (applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s)
      · exact applyAll_bd (Nat.one_lt_two_pow (by omega)) _ (by simp [Safe]) s h5
      · rw [v107, if_neg ht]
        split_ifs with h0
        · omega
        · have h2le : 2 ≤ s.w 107 := by omega
          have : Nat.log 2 (s.w 107 / 2) = Nat.log 2 (s.w 107) - 1 := Nat.log_div_base _ _
          have : 1 ≤ Nat.log 2 (s.w 107) := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2le)
          omega
      · simp)
    s1 ⟨by rw [e107, ed]; simp, by rw [e108, e107]; simp; omega, Or.inl ed, fr1, bd1⟩
  obtain ⟨st', c, r2, ⟨h1, h2, h3, h4, h5⟩, hf, hc⟩ := hl
  have h0 : st'.w 107 = 0 := by
    by_contra h; rw [h2, if_neg h] at hf; simp at hf
  have hlt : A < 2 ^ (st'.w d) := by
    by_contra hc'
    have : 1 ≤ A / 2 ^ (st'.w d) := (Nat.one_le_div_iff (by positivity)).mpr (by omega)
    omega
  have hd0 : st'.w d ≠ 0 := by intro h; rw [h] at hlt; simp at hlt; omega
  have hlog : Nat.log 2 A = st'.w d - 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rcases h3 with h | h
      · exact absurd h hd0
      · exact h
    · rw [Nat.sub_add_cancel (by omega)]; exact hlt
  refine ⟨st', _, Run.seq r1 r2, by omega, h4, h5, ?_⟩
  rw [e107, if_neg (by omega)] at hc
  have := ctl_le (W := W) (S := S)
  simp only [List.length_cons, List.length_nil] at hc ⊢
  nlinarith
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
theorem params (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    n < 2 ^ (Nat.log 2 (n + b) + 1) ∧ b < 2 ^ (Nat.log 2 (n + b) + 1) ∧
      n + b < 2 ^ (Nat.log 2 (n + b) + 1) := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + b)
  omega
theorem pow_small (L : ℕ) (hL : 1 ≤ L) : 4 * L + 2 ^ (2 * L) ≤ 2 ^ (16 * L) := by
  have h1 : L < 2 ^ L := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * L) * 2 ^ 3 ≤ 2 ^ (16 * L) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith
theorem setup_ok (n b : ℕ) (keys : List ℕ) (hn : 0 < n) (hb : 0 < b) (S : ℕ) (z : List Bool) :
    ∃ st c, Run (encodeKeys n b keys) (16 * (Nat.log 2 (n + b) + 1)) S setupP
        (St.init (Nat.log 2 (n + b) + 1) z) st c ∧
      SCtx n b (Nat.log 2 (n + b) + 1) (16 * (Nat.log 2 (n + b) + 1)) z st ∧
      c ≤ 100 * opCost (16 * (Nat.log 2 (n + b) + 1)) S * (Nat.log 2 (n + b) + 1 + 4) := by
  obtain ⟨hnL, hbL, _⟩ := params n b hn hb
  set L := Nat.log 2 (n + b) + 1 with hL
  set W := 16 * L with hW
  set x := encodeKeys n b keys with hx
  have hL1 : 1 ≤ L := by omega
  have hps : 4 * L + 2 ^ (2 * L) ≤ 2 ^ W := pow_small L hL1
  have hLW : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLlt : 2 ^ L < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have r1 := run_ops2 (x := x) (W := W) (S := S) [.getIA 0, .inc 5] (by simp [NoStk]) (by simp)
    (St.init L z)
  set s1 := applyAll x W [.getIA 0, .inc 5] (St.init L z) with hs1
  have b1 : Bd W s1 := by
    intro i; simp only [hs1, applyAll, Op.apply, set_w, St.init]
    split_ifs <;> omega
  have s1w0 : s1.w 0 = L := by simp [hs1, applyAll, Op.apply, St.init]
  have s1w5 : s1.w 5 = 1 := by simp [hs1, applyAll, Op.apply, St.init, Nat.mod_eq_of_lt h1W]
  obtain ⟨s2, c2, r2, s2w6, fr2, b2, hc2⟩ :=
    shlK_spec (x := x) (W := W) (S := S) 6 5 0 (by decide) (by decide) s1 b1
  rw [s1w5, s1w0, one_mul, Nat.mod_eq_of_lt hLlt] at s2w6
  have s2w0 : s2.w 0 = L := by rw [fr2.1 0 (by decide), s1w0]
  have s2ia : s2.ia = L := by rw [fr2.2.1]; simp [hs1, applyAll, Op.apply, St.init]
  set os3 : List Op := [.dec 6, .add 3 0 0, .add 3 3 0, .inc 3, .incIA, .loadIn 1, .band 1 1 6,
    .add 7 0 0, .inc 7, .setIA 7, .loadIn 2, .band 2 2 6] with hos3
  have r3 := run_ops2 (x := x) (W := W) (S := S) os3 (by simp [hos3, NoStk]) (by simp [hos3]) s2
  have b3 : Bd W (applyAll x W os3 s2) := applyAll_bd h1W _ (by simp [hos3, Safe]) s2 b2
  have hmask : (2 ^ L + (2 ^ W - 1)) % 2 ^ W = 2 ^ L - 1 :=
    dec_mod' (Nat.one_le_two_pow) hLlt
  have hn' : rdBits x (L + 1) W &&& (2 ^ L - 1) = n := by
    rw [rdBits_and_mask _ _ _ _ (by omega)]
    rw [rdBits_eq_of x (L + 1) L n 0 (fun t ht => by
      rw [hx, zero_add]; exact encodeKeys_n n b keys t ht)]
    simp [Nat.mod_eq_of_lt hnL]
  have hb' : rdBits x (2 * L + 1) W &&& (2 ^ L - 1) = b := by
    rw [rdBits_and_mask _ _ _ _ (by omega)]
    rw [rdBits_eq_of x (2 * L + 1) L b 0 (fun t ht => by
      rw [hx, zero_add]; exact encodeKeys_b n b keys t ht)]
    simp [Nat.mod_eq_of_lt hbL]
  have m1 : (L + L) % 2 ^ W = 2 * L := by rw [Nat.mod_eq_of_lt (by omega)]; ring
  have m2 : (2 * L + L) % 2 ^ W = 3 * L := by rw [Nat.mod_eq_of_lt (by omega)]; ring
  have m3 : (3 * L + 1) % 2 ^ W = 3 * L + 1 := Nat.mod_eq_of_lt (by omega)
  have m4 : (2 * L + 1) % 2 ^ W = 2 * L + 1 := Nat.mod_eq_of_lt (by omega)
  have m5 : (L + 1) % 2 ^ W = L + 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, Run.seq r1 (Run.seq r2 r3), ⟨?_, ?_, ?_, ?_, ?_, ?_, b3, ?_, ?_⟩, ?_⟩
  · simp [hos3, applyAll, Op.apply, s2w0]
  · simp [hos3, applyAll, Op.apply, s2w0, s2w6, hmask]
    rw [s2ia, m5, ← Nat.and_two_pow_sub_one_eq_mod]; exact hn'
  · simp [hos3, applyAll, Op.apply, s2w0, s2w6, s2ia, hmask, m1, m4, hb']
  · simp [hos3, applyAll, Op.apply, s2w0, m1, m2, m3]
  · simp [hos3, applyAll, Op.apply, fr2.2.2.2.1, hs1, St.init]
  · simp [hos3, applyAll, Op.apply, fr2.2.2.2.2, hs1, St.init]
  · simp [hos3, applyAll, Op.apply, s2w0, m1, m4]; omega
  · simp [hos3, applyAll, Op.apply, fr2.2.2.1, hs1, St.init]
  · simp only [hos3, List.length_cons, List.length_nil] at hc2 ⊢
    rw [s1w0] at hc2
    nlinarith
end CS494S.RL
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
theorem _root_.CS494S.SCtx.of_fr {n b L W : ℕ} {z : List Bool} {st st' : St} (h : SCtx n b L W z st)
    (hf : Fr (fun i => 4 ≤ i.val) st st') (hb : Bd W st') : SCtx n b L W z st' where
  w0 := (hf.1 0 (by decide)).trans h.w0
  w1 := (hf.1 1 (by decide)).trans h.w1
  w2 := (hf.1 2 (by decide)).trans h.w2
  w3 := (hf.1 3 (by decide)).trans h.w3
  dirty := hf.2.2.2.1.trans h.dirty
  stk := hf.2.2.2.2.trans h.stk
  bound := hb
  ia_lt := hf.2.1 ▸ h.ia_lt
  da_lt := hf.2.2.1 ▸ h.da_lt
theorem fr4 {M : Wd → Prop} {a b : St} (h : Fr M a b) (hm : ∀ i, M i → 4 ≤ i.val) :
    Fr (fun i => 4 ≤ i.val) a b := h.mono hm
theorem condL_ok (n b L W S : ℕ) (x z : List Bool) (st : St) (h : SCtx n b L W z st)
    (hW : W = 16 * L) (hL : L = Nat.log 2 (n + b) + 1) :
    ∃ st' c, Run x W S condLP st st' c ∧ SCtx n b L W z st' ∧
      st'.w 4 = (if regL n W then 1 else 0) ∧ c ≤ 1000 * opCost W S * (W + 1) := by
  have hnb : n + b < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + b)
  have hL1 : 1 ≤ L := by omega
  have hps : 4 * L + 2 ^ (2 * L) ≤ 2 ^ W := hW ▸ pow_small L hL1
  have hLW : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hb0 := h.bound
  set os1 : List Op := [.copy 16 0, .shl 16 16, .shl 16 16, .shl 16 16, .shl 16 16, .copy 17 1,
    .inc 17] with hos1
  have r1 := run_ops2 (x := x) (W := W) (S := S) os1 (by simp [hos1, NoStk]) (by simp [hos1]) st
  set s1 := applyAll x W os1 st with hs1
  have fr1 : Fr (fun i => 4 ≤ i.val) st s1 :=
    applyAll_fr _ _ (by simp [hos1, WritesIn, dst]) (by simp [hos1, Pure]) st
  have b1 : Bd W s1 := applyAll_bd h1W _ (by simp [hos1, Safe]) st hb0
  have c1 := h.of_fr fr1 b1
  have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
  have a1 : 2 * L % 2 ^ W = 2 * L := Nat.mod_eq_of_lt (by omega)
  have a2 : 2 * (2 * L) % 2 ^ W = 2 * (2 * L) := Nat.mod_eq_of_lt (by omega)
  have a3 : 2 * (2 * (2 * L)) % 2 ^ W = 2 * (2 * (2 * L)) := Nat.mod_eq_of_lt (by omega)
  have a4 : 2 * (2 * (2 * (2 * L))) % 2 ^ W = 2 * (2 * (2 * (2 * L))) :=
    Nat.mod_eq_of_lt (by omega)
  have s1w16 : s1.w 16 = W := by
    simp [hs1, hos1, applyAll, Op.apply, h.w0, a1, a2, a3, a4]; omega
  have s1w17 : s1.w 17 = n + 1 := by
    simp [hs1, hos1, applyAll, Op.apply, h.w1]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s2, c2, r2, s2w18, fr2, b2, hc2⟩ :=
    bitlen_spec (x := x) (W := W) (S := S) 18 17 (by decide) (by decide) s1 b1 (by omega)
  have c2' := c1.of_fr (fr4 fr2 (by rintro i (rfl|rfl|rfl) <;> decide)) b2
  rw [s1w17] at s2w18 hc2
  have s2w17 : s2.w 17 = n + 1 := by rw [fr2.1 17 (by decide), s1w17]
  have s2w16 : s2.w 16 = W := by rw [fr2.1 16 (by decide), s1w16]
  have hlg : Nat.log 2 (n + 1) + 2 ≤ L + 2 := by
    have : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 ^ L) := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by norm_num)] at this
    omega
  have r3 := run_ops2 (x := x) (W := W) (S := S) [.inc 18] (by simp [NoStk]) (by simp) s2
  set s3 := applyAll x W [.inc 18] s2 with hs3
  have b3 : Bd W s3 := applyAll_bd h1W _ (by simp [Safe]) s2 b2
  have fr3 : Fr (fun i => 4 ≤ i.val) s2 s3 :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s2
  have s3w18 : s3.w 18 = Nat.log 2 (n + 1) + 2 := by
    simp [hs3, applyAll, Op.apply, s2w18]; exact Nat.mod_eq_of_lt (by omega)
  have s3w17 : s3.w 17 = n + 1 := by simp [hs3, applyAll, Op.apply, s2w17]
  have s3w16 : s3.w 16 = W := by simp [hs3, applyAll, Op.apply, s2w16]
  obtain ⟨s4, c4, r4, s4w19, fr4', b4, hc4⟩ :=
    mulK_spec (x := x) (W := W) (S := S) 19 17 18 (by decide) (by decide) (by decide) s3 b3
  rw [s3w17, s3w18] at s4w19
  rw [s3w18] at hc4
  set P := (n + 1) * (Nat.log 2 (n + 1) + 2) with hPdef
  have hP : 4 * P < 2 ^ W := by
    have e1 : P ≤ 2 ^ L * (L + 2) := Nat.mul_le_mul (by omega) hlg
    have e2 : 4 * (L + 2) ≤ 2 ^ L * 12 := by
      have := (Nat.lt_two_pow_self (n := L)); omega
    have e3 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
    have e4 : 2 ^ (2 * L) * 2 ^ 4 ≤ 2 ^ W := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e5 : 4 * P ≤ 4 * (2 ^ L * (L + 2)) := by omega
    have e6 : 2 ^ L * (4 * (L + 2)) ≤ 2 ^ L * (2 ^ L * 12) := Nat.mul_le_mul_left _ e2
    have e7 : 2 ^ L * (2 ^ L * 12) = 12 * 2 ^ (2 * L) := by rw [← e3]; ring
    have e8 : 4 * (2 ^ L * (L + 2)) = 2 ^ L * (4 * (L + 2)) := by ring
    have e9 : 0 < 2 ^ (2 * L) := by positivity
    norm_num at e4
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at s4w19
  have s4w16 : s4.w 16 = W := by rw [fr4'.1 16 (by decide), s3w16]
  have r5 := run_ops2 (x := x) (W := W) (S := S) [.copy 21 19, .shl 19 19, .add 19 19 21, .lt 20 16 19, .eqz 4 20]
    (by simp [NoStk]) (by simp) s4
  have b5 : Bd W (applyAll x W [.copy 21 19, .shl 19 19, .add 19 19 21, .lt 20 16 19, .eqz 4 20] s4) :=
    applyAll_bd h1W _ (by simp [Safe]) s4 b4
  have fr5 : Fr (fun i => 4 ≤ i.val) s4
      (applyAll x W [.copy 21 19, .shl 19 19, .add 19 19 21, .lt 20 16 19, .eqz 4 20] s4) :=
    applyAll_fr _ _ (by simp [WritesIn, dst]) (by simp [Pure]) s4
  have frall : Fr (fun i => 4 ≤ i.val) st
      (applyAll x W [.copy 21 19, .shl 19 19, .add 19 19 21, .lt 20 16 19, .eqz 4 20] s4) :=
    ((fr1.trans (fr4 fr2 (by rintro i (rfl|rfl|rfl) <;> decide))).trans
      (fr3.trans (fr4 fr4' (by rintro i (rfl|rfl|rfl|rfl) <;> decide)))).trans fr5
  have q1 : 2 * P % 2 ^ W = 2 * P := Nat.mod_eq_of_lt (by omega)
  have q2 : (2 * P + P) % 2 ^ W = 2 * P + P := Nat.mod_eq_of_lt (by omega)
  have v4 : (applyAll x W [.copy 21 19, .shl 19 19, .add 19 19 21, .lt 20 16 19, .eqz 4 20] s4).w 4 =
      if (if W < 2 * P + P then 1 else 0) = 0 then 1 else 0 := by
    simp [applyAll, Op.apply, s4w19, s4w16, q1, q2]
  refine ⟨_, _, Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 r5))), h.of_fr frall b5, ?_, ?_⟩
  · rw [v4]
    have e : 2 * P + P = 3 * (n + 1) * (Nat.log 2 (n + 1) + 2) := by rw [hPdef]; ring
    rw [e]
    by_cases hr : regL n W
    · rw [if_pos hr, if_neg (not_lt.mpr hr)]; simp
    · rw [if_neg hr, if_pos (lt_of_not_ge hr)]; simp
  · have hlogW : Nat.log 2 (n + 1) + 2 ≤ W := by omega
    have := ctl_le (W := W) (S := S)
    have e2 : c2 ≤ (W + 3) * (5 * opCost W S) := hc2.trans (Nat.mul_le_mul_right _ (by omega))
    have e4 : c4 ≤ (W + 5) * (5 * opCost W S) := hc4.trans (Nat.mul_le_mul_right _ (by omega))
    have l1 : os1.length = 7 := by rw [hos1]; rfl
    simp only [l1, List.length_cons, List.length_nil]
    generalize opCost W S = U at e2 e4 ⊢
    nlinarith
end CS494S.RL
end

section
set_option autoImplicit false
namespace CS494S.RL
open CS494S CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
structure Par (n b L W f q rr : ℕ) : Prop where
  hn : 0 < n
  hb : 0 < b
  hL : L = Nat.log 2 (n + b) + 1
  hW : W = 16 * L
  reg : regL n W
  hf : f = Nat.log 2 n + 1
  hq : q * W + rr = b
  hrr : rr < W
structure GC (n b L W f q rr : ℕ) (st : St) : Prop where
  w0 : st.w 0 = L
  w1 : st.w 1 = n
  w2 : st.w 2 = b
  w3 : st.w 3 = 3 * L + 1
  w16 : st.w 16 = W
  w17 : st.w 17 = f
  w18 : st.w 18 = 2 ^ f - 1
  w19 : st.w 19 = q
  w20 : st.w 20 = rr
  w21 : st.w 21 = 2 ^ rr - 1
  bd : BdA W st
theorem GC.of_keep {n b L W f q rr : ℕ} {st st' : St} (h : GC n b L W f q rr st)
    {M : Wd → Prop} (hk : Keep M st st') (hM : ∀ i, M i → 22 ≤ i.val) (hb : BdA W st') :
    GC n b L W f q rr st' where
  w0 := (hk 0 (fun h => by have := hM _ h; simp at this)).trans h.w0
  w1 := (hk 1 (fun h => by have := hM _ h; simp at this)).trans h.w1
  w2 := (hk 2 (fun h => by have := hM _ h; simp at this)).trans h.w2
  w3 := (hk 3 (fun h => by have := hM _ h; simp at this)).trans h.w3
  w16 := (hk 16 (fun h => by have := hM _ h; simp at this)).trans h.w16
  w17 := (hk 17 (fun h => by have := hM _ h; simp at this)).trans h.w17
  w18 := (hk 18 (fun h => by have := hM _ h; simp at this)).trans h.w18
  w19 := (hk 19 (fun h => by have := hM _ h; simp at this)).trans h.w19
  w20 := (hk 20 (fun h => by have := hM _ h; simp at this)).trans h.w20
  w21 := (hk 21 (fun h => by have := hM _ h; simp at this)).trans h.w21
  bd := hb
theorem pow_small2 (L : ℕ) (hL : 1 ≤ L) : 64 * L + 2 * 2 ^ (2 * L) < 2 ^ (16 * L) := by
  have h1 : L < 2 ^ L := Nat.lt_two_pow_self
  have h2 : 2 ^ L * 2 ^ 6 ≤ 2 ^ (8 * L) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * L) ≤ 2 ^ (8 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (8 * L) * 2 ^ 2 ≤ 2 ^ (16 * L) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h2 h4
  omega
namespace Par
variable {n b L W f q rr : ℕ} (p : Par n b L W f q rr)
include p
theorem L1 : 1 ≤ L := by rw [p.hL]; omega
theorem nbL : n + b < 2 ^ L := p.hL ▸ Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + b)
theorem W1 : 16 ≤ W := by rw [p.hW]; have := p.L1; omega
theorem h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by have := p.W1; omega)
theorem WltW : W < 2 ^ W := Nat.lt_two_pow_self
theorem nf : n < 2 ^ f := p.hf ▸ Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
theorem f_le : f ≤ Nat.log 2 (n + 1) + 1 := by
  rw [p.hf]; have := Nat.log_mono_right (b := 2) (show n ≤ n + 1 by omega); omega
theorem fn : f * (n + 1) ≤ W := by
  have r := p.reg
  unfold regL at r
  have := p.f_le
  have : f * (n + 1) ≤ (Nat.log 2 (n + 1) + 2) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem fW : f < W := by
  have := p.fn
  have : f * 2 ≤ f * (n + 1) := Nat.mul_le_mul_left _ (by have := p.hn; omega)
  have := p.hf
  omega
theorem qW : q * W ≤ b := by have := p.hq; omega
theorem big : 3 * L + 1 + n * b + 2 * W < 2 ^ W := by
  have h := pow_small2 L p.L1
  rw [← p.hW] at h
  have hn := p.nbL
  have e : n * b ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul (by omega) (by omega)
  have e2 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have := p.hW
  have := p.L1
  omega
end Par
end CS494S.RL
end


