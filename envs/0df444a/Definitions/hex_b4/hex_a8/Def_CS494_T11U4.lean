-- Prove2me | Definitions.hex_b4.hex_a8.Def_CS494_T11U4
-- name    : CS494_T11U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:18:15.774714+00:00
-- url     : https://prove2.me/theorems/b4a8c7f0-daa6-56d4-9f5c-b93d8699ad5e
-- title:
--   Catalytic circuit evaluation library, unit 4 (driver, setup, output pass)
-- statement:
--   Library unit for the machine-level formalization of Theorem 1.1 (catalytic evaluation of symmetric circuits): structured machine code and its compiler to the catalytic machine model, a word machine (L1) with Hoare-style specifications and macros, the abstract Cook-trick recursion over registers, and the register/encoding layouts used by the evaluator. It contains definitions together with the lemmas about them that later units use.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1, proof of Theorem 1.1

import Definitions.hex_b8.hex_be.Def_CS494_T11U2
import Definitions.hex_71.hex_18.Def_CS494_T11U3

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
theorem runA_spec (bwd : Bool) (hS : C.depth + 1 ≤ S) :
    Spec (C.encode xin) (wOf C) S (runA bwd)
      (fun st => Ctx C xin (wOf C) st ∧ st.w 16 ≤ C.depth ∧ st.stk = [])
      (fun st st' =>
        decode C st'.dirty = cookA C (NC C) xin (st.w 16) (!bwd) (decode C st.dirty) ∧
        RegFrame C st.dirty st'.dirty ∧ Ctx C xin (wOf C) st' ∧ st'.stk = [] ∧
        st'.w 16 = st.w 16)
      (fun st => 2 ^ (st.w 16 + 2) * (stepBound C (wOf C) S + 100 * stepC (wOf C) S)) :=
  runA_spec_of C xin S (fun k pos => stepProg_spec C xin S k pos)
    (fun pos => stepInProg_spec C xin S pos) bwd hS
end CS494
end

section
set_option autoImplicit false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
def Runs (x : List Bool) (W S : ℕ) (P : Prog) (st : St) (R : St → Prop) (c : ℕ) : Prop :=
  ∃ st' c', Run x W S P st st' c' ∧ R st' ∧ c' ≤ c
def WB (W : ℕ) (st : St) : Prop :=
  (∀ i, st.w i < 2 ^ W) ∧ st.ia < 2 ^ W ∧ st.da < 2 ^ W ∧ ∀ f ∈ st.stk, f < 16
theorem wb_set {W : ℕ} {st : St} (h : WB W st) (d : Wd) {v : ℕ} (hv : v < 2 ^ W) :
    WB W (st.set d v) := by
  refine ⟨fun i => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  simp only [St.set, Function.update_apply]
  split_ifs
  · exact hv
  · exact h.1 i
theorem op_wb {x : List Bool} {W S : ℕ} (hW : 4 ≤ W) {st : St} (o : Op) (hv : o.Valid S st)
    (h : WB W st) : WB W (o.apply x W st) := by
  have h16 : 16 ≤ 2 ^ W := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hpos : 0 < 2 ^ W := by positivity
  have h01 : ∀ b : Prop, [Decidable b] → (if b then 1 else 0 : ℕ) < 2 ^ W := by
    intro b _; split_ifs <;> omega
  have h10 : ∀ b : Prop, [Decidable b] → (if b then 0 else 1 : ℕ) < 2 ^ W := by
    intro b _; split_ifs <;> omega
  obtain ⟨hw, hia, hda, hs⟩ := h
  cases o with
  | zero d => exact wb_set ⟨hw, hia, hda, hs⟩ d hpos
  | inc d => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.mod_lt _ hpos)
  | dec d => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.mod_lt _ hpos)
  | add d a b => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.mod_lt _ hpos)
  | sub d a b => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.mod_lt _ hpos)
  | copy d a => exact wb_set ⟨hw, hia, hda, hs⟩ d (hw a)
  | shl d a => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.mod_lt _ hpos)
  | shr d a => exact wb_set ⟨hw, hia, hda, hs⟩ d (lt_of_le_of_lt (Nat.div_le_self _ _) (hw a))
  | band d a b => exact wb_set ⟨hw, hia, hda, hs⟩ d (lt_of_le_of_lt Nat.and_le_left (hw a))
  | bor d a b => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.or_lt_two_pow (hw a) (hw b))
  | bxor d a b => exact wb_set ⟨hw, hia, hda, hs⟩ d (Nat.xor_lt_two_pow (hw a) (hw b))
  | lt d a b => exact wb_set ⟨hw, hia, hda, hs⟩ d (h01 _)
  | eqz d a => exact wb_set ⟨hw, hia, hda, hs⟩ d (h01 _)
  | nez d a => exact wb_set ⟨hw, hia, hda, hs⟩ d (h10 _)
  | setIA a => exact ⟨hw, hw a, hda, hs⟩
  | getIA d => exact wb_set ⟨hw, hia, hda, hs⟩ d hia
  | incIA => exact ⟨hw, Nat.mod_lt _ hpos, hda, hs⟩
  | setDA a => exact ⟨hw, hia, hw a, hs⟩
  | getDA d => exact wb_set ⟨hw, hia, hda, hs⟩ d hda
  | incDA => exact ⟨hw, hia, Nat.mod_lt _ hpos, hs⟩
  | readIn d => exact wb_set ⟨hw, hia, hda, hs⟩ d (h01 _)
  | readD d => exact wb_set ⟨hw, hia, hda, hs⟩ d (h01 _)
  | writeD a => exact ⟨hw, hia, hda, hs⟩
  | push c =>
    refine ⟨hw, hia, hda, ?_⟩
    intro f hf
    simp only [Op.apply, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hf
    · exact hs f hf
    · exact hf ▸ hv.1
  | pop d =>
    have hl : st.stk.getLastD 0 < 16 := by
      rcases List.eq_nil_or_concat st.stk with he | ⟨L, b, he⟩
      · simp [he]
      · have hb : b ∈ st.stk := by rw [he]; simp
        rw [he, List.concat_eq_append, List.getLastD_concat]; exact hs b hb
    have h1 := wb_set ⟨hw, hia, hda, hs⟩ d (lt_of_lt_of_le hl h16)
    simp only [Op.apply]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun f hf => hs f (List.dropLast_subset _ hf)⟩
theorem run_wb {x : List Bool} {W S : ℕ} (hW : 4 ≤ W) {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) : WB W st → WB W st' := by
  induction h with
  | op hv => exact op_wb hW _ hv
  | seq _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => exact id
  | loopT _ _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
namespace Runs
variable {x : List Bool} {W S : ℕ}
theorem mono {P : Prog} {st : St} {R R' : St → Prop} {c c' : ℕ} (h : Runs x W S P st R c)
    (hR : ∀ s, R s → R' s) (hc : c ≤ c') : Runs x W S P st R' c' := by
  obtain ⟨s, k, hr, hs, hk⟩ := h
  exact ⟨s, k, hr, hR s hs, hk.trans hc⟩
theorem seq {P Q : Prog} {st : St} {R : St → Prop} {c1 c2 : ℕ}
    (h : Runs x W S P st (fun s => Runs x W S Q s R c2) c1) :
    Runs x W S (.seq P Q) st R (c1 + c2) := by
  obtain ⟨s, k, hr, ⟨s2, k2, hr2, hR, hk2⟩, hk⟩ := h
  exact ⟨s2, k + k2, Run.seq hr hr2, hR, Nat.add_le_add hk hk2⟩
theorem op {o : Op} {st : St} {R : St → Prop} (hv : o.Valid S st) (hR : R (o.apply x W st)) :
    Runs x W S (.op o) st R (opCost W S) :=
  ⟨_, _, Run.op hv, hR, le_rfl⟩
theorem seq_op {o : Op} {Q : Prog} {st : St} {R : St → Prop} {c : ℕ} (hv : o.Valid S st)
    (h : Runs x W S Q (o.apply x W st) R c) : Runs x W S (.seq (.op o) Q) st R (opCost W S + c) :=
  seq (op hv h)
theorem of_spec (hW : 4 ≤ W) {P : Prog} {pre : St → Prop} {post : St → St → Prop}
    {cost : St → ℕ} (hs : Spec x W S P pre post cost) {st : St} (hpre : pre st) (hwb : WB W st)
    {R : St → Prop} (hR : ∀ st', post st st' → WB W st' → R st') :
    Runs x W S P st R (cost st) := by
  obtain ⟨s, k, hr, hp, hk⟩ := hs st hpre
  exact ⟨s, k, hr, hR s hp (run_wb hW hr hwb), hk⟩
theorem ite {k : Wd} {P Q : Prog} {st : St} {R : St → Prop} {c : ℕ}
    (hP : st.w k % 2 = 1 → Runs x W S P st R c) (hQ : st.w k % 2 = 0 → Runs x W S Q st R c) :
    Runs x W S (.ite k P Q) st R (c + ctlCost) := by
  rcases Nat.mod_two_eq_zero_or_one (st.w k) with h0 | h1
  · obtain ⟨s, c', hr, hR, hc⟩ := hQ h0
    exact ⟨s, c' + ctlCost, Run.iteF h0 hr, hR, by omega⟩
  · obtain ⟨s, c', hr, hR, hc⟩ := hP h1
    exact ⟨s, c' + ctlCost, Run.iteT h1 hr, hR, by omega⟩
theorem loop {k : Wd} {P : Prog} (Inv : St → Prop) (μ F : St → ℕ) {R : St → Prop}
    (hexit : ∀ s, Inv s → s.w k % 2 = 0 → R s ∧ ctlCost ≤ F s)
    (hbody : ∀ s, Inv s → s.w k % 2 = 1 → ∃ cb, Runs x W S P s
      (fun s' => Inv s' ∧ μ s' < μ s ∧ cb + F s' + ctlCost ≤ F s) cb) :
    ∀ s, Inv s → Runs x W S (.loop k P) s R (F s) := by
  intro s hs
  induction hm : μ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (s.w k) with h0 | h1
    · obtain ⟨hR, hc⟩ := hexit s hs h0
      exact ⟨s, ctlCost, Run.loopF h0, hR, hc⟩
    · obtain ⟨cb, s1, c1, hr1, ⟨hi1, hμ, hF⟩, hc1⟩ := hbody s hs h1
      obtain ⟨s2, c2, hr2, hR2, hc2⟩ := ih (μ s1) (hm ▸ hμ) s1 hi1 rfl
      exact ⟨s2, c1 + c2 + ctlCost, Run.loopT h1 hr1 hr2, hR2, by omega⟩
end Runs
theorem spec_of_runs {x : List Bool} {W S : ℕ} {P : Prog} {pre : St → Prop}
    {post : St → St → Prop} {cost : St → ℕ}
    (h : ∀ st, pre st → Runs x W S P st (post st) (cost st)) : Spec x W S P pre post cost :=
  fun st hst => h st hst
end F7
end CS494
end

section
set_option linter.unusedSimpArgs false
set_option autoImplicit false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
variable {x : List Bool} {W S : ℕ}
theorem fieldVal_succ (x : List Bool) (p t : ℕ) :
    fieldVal x p (t + 1) = fieldVal x p t + (x.getD (p + t) false).toNat * 2 ^ t := by
  simp [fieldVal, List.range_succ]
theorem fieldVal_lt (x : List Bool) (p t : ℕ) : fieldVal x p t < 2 ^ t := by
  induction t with
  | zero => simp [fieldVal]
  | succ t ih =>
    rw [fieldVal_succ, pow_succ]
    cases x.getD (p + t) false <;> simp <;> omega
theorem runs_skip {st : St} {R : St → Prop} (h : R st) : Runs x W S skip st R (opCost W S) :=
  Runs.op (o := .copy 47 47) trivial (by simp only [Op.apply]; rw [St.set_self]; exact h)
theorem runs_seq_skip {Q : Prog} {st : St} {R : St → Prop} {c : ℕ} (h : Runs x W S Q st R c) :
    Runs x W S (.seq skip Q) st R (opCost W S + c) :=
  Runs.seq_op (o := .copy 47 47) trivial (by simp only [Op.apply]; rw [St.set_self]; exact h)
theorem Runs.bind {P Q : Prog} {st : St} {R1 R : St → Prop} {c1 c2 : ℕ}
    (h : Runs x W S P st R1 c1) (h2 : ∀ s, R1 s → Runs x W S Q s R c2) :
    Runs x W S (.seq P Q) st R (c1 + c2) :=
  Runs.seq (Runs.mono h h2 le_rfl)
theorem runs_incs (d : Wd) (st : St) (v : ℕ) :
    ∀ c, v + c < 2 ^ W →
      Runs x W S (incs d c) (st.set d v) (fun s => s = st.set d (v + c)) ((c + 1) * opCost W S) := by
  intro c
  induction c with
  | zero => intro _; simpa [incs] using runs_skip (x := x) (W := W) (S := S) (R := fun s => s = st.set d v) rfl
  | succ c ih =>
    intro hc
    have h1 := ih (by omega)
    have := Runs.bind (Q := .op (.inc d)) h1 (R := fun s => s = st.set d (v + (c + 1)))
      (c2 := opCost W S) (fun s hs => by
        subst hs
        refine Runs.op trivial ?_
        simp only [Op.apply]
        have e : ((st.set d (v + c)).w d + 1) % 2 ^ W = v + (c + 1) := by
          simp only [St.set_w, if_true]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [e]; simp [St.set])
    refine Runs.mono this (fun _ h => h) (by ring_nf; omega)
theorem runs_setc (d : Wd) (c : ℕ) (hc : c < 2 ^ W) (st : St) :
    Runs x W S (setc d c) st (fun s => s = st.set d c) ((c + 2) * opCost W S) := by
  have := Runs.bind (P := .op (.zero d)) (Q := incs d c) (st := st)
    (R1 := fun s => s = st.set d 0) (Runs.op trivial rfl)
    (fun s hs => by subst hs; have := runs_incs (x := x) (W := W) (S := S) d st 0 c (by omega)
                    simpa [St.set, Function.update_idem] using this)
  exact Runs.mono this (fun _ h => h) (by ring_nf; omega)
theorem runs_ite_set (k : Wd) (d : Wd) (v : ℕ) (st : St) (o : Op) (hval : o.Valid S st)
    (ho : o.apply x W st = st.set d v) :
    Runs x W S (.ite k (.op o) skip) st
      (fun s => s = st.set d (if st.w k % 2 = 1 then v else st.w d)) (opCost W S + ctlCost) := by
  apply Runs.ite
  · intro h1; refine Runs.op ?_ ?_
    · exact hval
    · simp [h1, ho]
  · intro h0; refine runs_skip ?_; simp [h0, St.set_self]
theorem readField_runs (d : Wd) (hd : ¬ IsScr d) (hdL : d ≠ LW) (hW : 4 ≤ W) (st : St)
    (hL : st.w LW < W) (hia : st.ia + st.w LW < 2 ^ W) :
    Runs x W S (readField d) st
      (fun s => s.w d = fieldVal x st.ia (st.w LW) ∧ KeepW (fun i => i = d ∨ IsScr i) st s ∧
        s.ia = st.ia + st.w LW ∧ s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk)
      (10 * (st.w LW + 2) * stepC W S) := by
  set L := st.w LW with hLdef
  have hpow : ∀ t, t ≤ L → 2 ^ t < 2 ^ W := fun t ht =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  let Inv : St → Prop := fun s => ∃ t, t ≤ L ∧ s.w d = fieldVal x st.ia t ∧ s.w 43 = 2 ^ t ∧
    s.w 44 = L - t ∧ s.w 46 = (if L - t = 0 then 0 else 1) ∧ s.ia = st.ia + t ∧
    (∀ i, ¬ (i = d ∨ IsScr i) → s.w i = st.w i) ∧ s.da = st.da ∧ s.dirty = st.dirty ∧
    s.stk = st.stk
  have hloop := Runs.loop (x := x) (W := W) (S := S) (k := 46)
    (P := seqs [.op (.readIn 45), .ite 45 (.op (.bor d d 43)) skip, .op (.shl 43 43),
      .op .incIA, .op (.dec 44), .op (.nez 46 44)])
    Inv (fun s => s.w 44) (fun s => s.w 44 * (6 * opCost W S + 2 * ctlCost) + ctlCost)
    (R := fun s => s.w d = fieldVal x st.ia L ∧ KeepW (fun i => i = d ∨ IsScr i) st s ∧
        s.ia = st.ia + L ∧ s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk)
    (by
      rintro s ⟨t, ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ h0
      have : L - t = 0 := by by_contra hne; rw [if_neg hne] at h4; omega
      have : t = L := by omega
      subst this
      exact ⟨⟨h1, h6, h5, h7, h8, h9⟩, by omega⟩)
    (by
      rintro s ⟨t, ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ h0
      have hne : L - t ≠ 0 := by intro he; rw [if_pos he] at h4; omega
      have htL : t < L := by omega
      refine ⟨6 * opCost W S + ctlCost, ?_⟩
      simp only [seqs]
      refine Runs.mono (c := opCost W S + ((opCost W S + ctlCost) + (opCost W S +
        (opCost W S + (opCost W S + opCost W S))))) ?_ (fun _ h => h) (by omega)
      refine Runs.seq_op trivial ?_
      set s1 := Op.apply x W s (.readIn 45) with hs1
      refine Runs.bind (runs_ite_set 45 d (s1.w d ||| s1.w 43) s1 (.bor d d 43) trivial rfl) ?_
      intro s2 hs2
      subst hs2
      refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.seq_op trivial (Runs.op trivial ?_)))
      have hdi : ∀ i : Wd, i = 45 ∨ i = 43 ∨ i = 44 ∨ i = 46 → i ≠ d := by
        rintro i hi rfl; apply hd; rcases hi with h | h | h | h <;> simp [IsScr, h]
      have e45 := hdi 45 (by simp); have e43 := hdi 43 (by simp)
      have e44 := hdi 44 (by simp); have e46 := hdi 46 (by simp)
      have hfl := fieldVal_lt x st.ia t
      have hp1 := hpow (t + 1) (by omega)
      have hwd : (if (if x.getD s.ia false = true then 1 else 0) % 2 = 1 then
          fieldVal x st.ia t ||| 2 ^ t else fieldVal x st.ia t) = fieldVal x st.ia (t + 1) := by
        rw [fieldVal_succ, ← h5]
        cases x.getD s.ia false
        · simp
        · simp [Nat.or_two_pow_eq_add_of_lt hfl]
      have hw44 : (L - t + (2 ^ W - 1)) % 2 ^ W = L - (t + 1) := by
        rw [show L - t + (2 ^ W - 1) = (L - (t + 1)) + 2 ^ W by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hw43 : (2 * 2 ^ t) % 2 ^ W = 2 ^ (t + 1) := by
        rw [← pow_succ', Nat.mod_eq_of_lt hp1]
      have hia' : (st.ia + t + 1) % 2 ^ W = st.ia + (t + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [h5] at hwd; simp only [List.getD_eq_getElem?_getD] at hwd
      refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals try (simp [s1, Op.apply, e45, e43, e44, e46, e45.symm, e43.symm, e44.symm,
          e46.symm, h1, h2, h3, h5, h7, h8, h9, hwd, hw44, hw43, hia']; done)
      · intro i hi
        have hid : i ≠ d := fun h => hi (Or.inl h)
        have his : ¬ IsScr i := fun h => hi (Or.inr h)
        have n43 : i ≠ 43 := fun h => his (h ▸ by decide)
        have n44 : i ≠ 44 := fun h => his (h ▸ by decide)
        have n45 : i ≠ 45 := fun h => his (h ▸ by decide)
        have n46 : i ≠ 46 := fun h => his (h ▸ by decide)
        simp [s1, Op.apply, n43, n44, n45, n46, hid, h6 i (by tauto)]
      · simp [s1, Op.apply, e43, e44, e45, e46, e45.symm, e43.symm, e44.symm, e46.symm, h3, hw44]
        omega
      · simp [s1, Op.apply, e43, e44, e45, e46, e45.symm, e43.symm, e44.symm, e46.symm, h3, hw44]
        rw [show L - t = L - (t + 1) + 1 by omega, Nat.succ_mul]; linarith)
  have h2W : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e43 : (43 : Wd) ≠ d := fun h => hd (h ▸ by decide)
  have e44 : (44 : Wd) ≠ d := fun h => hd (h ▸ by decide)
  have e46 : (46 : Wd) ≠ d := fun h => hd (h ▸ by decide)
  have dL : (0 : Wd) ≠ d := fun h => hdL (h ▸ rfl)
  simp only [readField, seqs]
  refine Runs.mono (c := opCost W S + ((1 + 2) * opCost W S + (opCost W S + (opCost W S +
    (L * (6 * opCost W S + 2 * ctlCost) + ctlCost))))) ?_ (fun _ h => h) ?_
  · refine Runs.seq_op trivial (Runs.bind (runs_setc 43 1 h2W _) (fun s hs => ?_))
    subst hs
    refine Runs.seq_op trivial (Runs.seq_op trivial ?_)
    refine Runs.mono (hloop _ ?_) (fun _ h => h) (le_of_eq ?_)
    swap
    · simp [Op.apply, e43, e44, e46, e43.symm, e44.symm, e46.symm, hLdef, LW, dL, dL.symm]
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (simp [Op.apply, e43, e44, e46, e43.symm, e44.symm, e46.symm, hLdef, fieldVal,
      LW, dL, dL.symm]; done)
    · intro i hi
      have hid : i ≠ d := fun h => hi (Or.inl h)
      have his : ¬ IsScr i := fun h => hi (Or.inr h)
      have n43 : i ≠ 43 := fun h => his (h ▸ by decide)
      have n44 : i ≠ 44 := fun h => his (h ▸ by decide)
      have n46 : i ≠ 46 := fun h => his (h ▸ by decide)
      simp [Op.apply, n43, n44, n46, hid]
  · unfold stepC; nlinarith
end F7
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
theorem Runs.wb {x : List Bool} {W S : ℕ} (hW : 4 ≤ W) {P : Prog} {st : St} {R : St → Prop}
    {c : ℕ} (h : Runs x W S P st R c) (hwb : WB W st) :
    Runs x W S P st (fun s => R s ∧ WB W s) c := by
  obtain ⟨s, k, hr, hR, hk⟩ := h
  exact ⟨s, k, hr, ⟨hR, run_wb hW hr hwb⟩, hk⟩
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
theorem wOf_ge : 8 ≤ wOf C := by have := fw_pos C; unfold wOf; omega
theorem cap_ge_out (hC : C.WellFormed) :
    outPos C + 2 * C.fieldWidth * C.outputs.length ≤ capacity C.wireCount C.depth := by
  have h1 := outPos_bound C hC
  have hL := fw_pos C
  unfold capacity
  rw [capL_eq]
  have : 8 * C.fieldWidth * (C.wireCount + C.depth + 2) ≤
      C.fieldWidth * (8 * C.fieldWidth * (C.wireCount + C.depth + 2)) :=
    Nat.le_mul_of_pos_left _ hL
  omega
theorem pos_lt (hC : C.WellFormed) (p : ℕ) (hp : p ≤ outPos C + 2 * C.fieldWidth * C.outputs.length) :
    p < 2 ^ wOf C :=
  lt_of_le_of_lt (hp.trans (cap_ge_out C hC)) (capacity_lt C)
theorem readField_runsW (d : Wd) (hd : ¬ IsScr d) (hdL : d ≠ LW) (st : St) (hwb : WB (wOf C) st)
    (L : ℕ) (hLw : st.w LW = L) (hL : L < wOf C) (hia : st.ia + L < 2 ^ wOf C) :
    Runs (C.encode xin) (wOf C) S (readField d) st
      (fun s => s.w d = fieldVal (C.encode xin) st.ia L ∧ KeepW (fun i => i = d ∨ IsScr i) st s ∧
        s.ia = st.ia + L ∧ s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧ WB (wOf C) s)
      (10 * (L + 2) * stepC (wOf C) S) := by
  subst hLw
  have := Runs.wb (by have := wOf_ge C; omega)
    (readField_runs (x := C.encode xin) (S := S) d hd hdL (by have := wOf_ge C; omega) st hL hia) hwb
  exact Runs.mono this (fun s ⟨⟨a, b, c, e, f, g⟩, h⟩ => ⟨a, b, c, e, f, g, h⟩) le_rfl
theorem mulW_runsW (d a b : Wd) (hd : ¬ IsScr d) (hb40 : b ≠ 40) (st : St) (hwb : WB (wOf C) st)
    (hab : st.w a * st.w b < 2 ^ wOf C) :
    Runs (C.encode xin) (wOf C) S (mulW d a b) st
      (fun s => s.w d = st.w a * st.w b ∧ KeepW (fun i => i = d ∨ IsScr i) st s ∧
        s.ia = st.ia ∧ s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧ WB (wOf C) s)
      (10 * (wOf C + 2) * stepC (wOf C) S) :=
  Runs.of_spec (by have := wOf_ge C; omega) (mulW_spec d a b hd hb40) ⟨hwb.1, hab⟩ hwb
    (fun _ ⟨a, b, c, e, f, g⟩ h => ⟨a, b, c, e, f, g, h⟩)
def skC (W S L : ℕ) : ℕ := 10 * (L + 2) * stepC W S + 10 * (W + 2) * stepC W S + 6 * opCost W S
theorem skipGate_runs (hC : C.WellFormed) (hx : xin.length = C.numInputs) (st : St)
    (hwb : WB (wOf C) st) (hLw : st.w LW = C.fieldWidth) (lam i : ℕ) (hl : 1 ≤ lam)
    (hd : lam ≤ C.depth) (hi : i < C.layerSize lam) (hia : st.ia = gatePos C lam i) :
    Runs (C.encode xin) (wOf C) S skipGate st
      (fun s => s.ia = gatePos C lam (i + 1) ∧
        KeepW (fun j => j = 19 ∨ j = 24 ∨ j = 35 ∨ IsScr j) st s ∧
        s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧ WB (wOf C) s)
      (skC (wOf C) S C.fieldWidth) := by
  have hW := wOf_ge C
  have hend := gate_end C hC lam i hl hd hi
  have hsucc := gatePos_succ C lam i hl hi
  have henc := (enc_gate C xin hC hx lam i hl hd hi).1
  have hLW : C.fieldWidth < wOf C := by unfold wOf; have := fw_pos C; omega
  have hglen : gateLen C.fieldWidth (gateAt C ⟨lam, i⟩) = C.fieldWidth +
      2 * (C.fieldWidth * (gateAt C ⟨lam, i⟩).inputs.length) +
      ((gateAt C ⟨lam, i⟩).inputs.length + 1) := by unfold gateLen; ring
  have hlt := pos_lt C hC (gatePos C lam i + gateLen C.fieldWidth (gateAt C ⟨lam, i⟩))
    (by omega)
  generalize C.fieldWidth = L at *
  generalize (gateAt C ⟨lam, i⟩).inputs.length = f at *
  generalize gateLen L (gateAt C ⟨lam, i⟩) = gl at *
  subst hglen
  suffices key : Runs (C.encode xin) (wOf C) S skipGate st
      (fun s => s.ia = gatePos C lam (i + 1) ∧
        KeepW (fun j => j = 19 ∨ j = 24 ∨ j = 35 ∨ IsScr j) st s ∧
        s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk) (skC (wOf C) S L) by
    exact Runs.mono (Runs.wb (by omega) key hwb)
      (fun s ⟨⟨a, b, c, d, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩) le_rfl
  simp only [skipGate, seqs]
  refine Runs.mono (c := 10 * (L + 2) * stepC (wOf C) S + (10 * (wOf C + 2) * stepC (wOf C) S +
    (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
    (opCost (wOf C) S + opCost (wOf C) S))))))) ?_ (fun _ h => h) (by unfold skC; omega)
  refine Runs.bind (readField_runsW C xin 24 (by decide) (by decide) st hwb L hLw hLW
    (by rw [hia]; omega)) (fun s1 ⟨h1d, h1k, h1ia, h1da, h1dirty, h1stk, h1wb⟩ => ?_)
  rw [hia, henc] at h1d
  have hs1L : s1.w LW = L := by rw [h1k LW (by decide), hLw]
  refine Runs.bind (mulW_runsW C xin 35 LW 24 (by decide) (by decide) s1 h1wb
    (by rw [hs1L, h1d]; omega)) (fun s2 ⟨h2d, h2k, h2ia, h2da, h2dirty, h2stk, h2wb⟩ => ?_)
  rw [hs1L, h1d] at h2d
  have h24 : s2.w 24 = f := by rw [h2k 24 (by decide), h1d]
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.seq_op trivial (Runs.seq_op trivial
    (Runs.seq_op trivial (Runs.op trivial ?_)))))
  have e1 : (2 * (L * f)) % 2 ^ wOf C = 2 * (L * f) := Nat.mod_eq_of_lt (by omega)
  have e2 : (2 * (L * f) + f) % 2 ^ wOf C = 2 * (L * f) + f := Nat.mod_eq_of_lt (by omega)
  have e3 : (2 * (L * f) + f + 1) % 2 ^ wOf C = 2 * (L * f) + f + 1 := Nat.mod_eq_of_lt (by omega)
  have e4 : (gatePos C lam i + L + (2 * (L * f) + f + 1)) % 2 ^ wOf C =
      gatePos C lam (i + 1) := by
    rw [Nat.mod_eq_of_lt (by omega), hsucc]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Op.apply, h2d, h24, e1, e2, e3, h2ia, h1ia, hia, e4]
  · intro j hj
    have n19 : j ≠ 19 := fun h => hj (Or.inl h)
    have n24 : j ≠ 24 := fun h => hj (Or.inr (Or.inl h))
    have n35 : j ≠ 35 := fun h => hj (Or.inr (Or.inr (Or.inl h)))
    have nS : ¬ IsScr j := fun h => hj (Or.inr (Or.inr (Or.inr h)))
    simp only [Op.apply, St.set_w, n19, n35, if_false]
    rw [h2k j (fun h => h.elim n35 nS), h1k j (fun h => h.elim n24 nS)]
  · simp [Op.apply, h2da, h1da]
  · simp [Op.apply, h2dirty, h1dirty]
  · simp [Op.apply, h2stk, h1stk]
end F7
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
def gpC (W S : ℕ) : ℕ := 140 * stepC W S
theorem gate_cost_le (L : ℕ) (hL : 1 ≤ L) (W S : ℕ) (hW : W = 8 * L) (g : SymGate) :
    opCost W S + skC W S L + 2 * opCost W S + ctlCost ≤ gateLen L g * gpC W S := by
  have h1 : L + 1 ≤ gateLen L g := by unfold gateLen; omega
  have h2 : (L + 1) * gpC W S ≤ gateLen L g * gpC W S := Nat.mul_le_mul_right _ h1
  unfold skC gpC at *
  unfold stepC at *
  subst hW
  nlinarith
theorem hdr_cost_le (L : ℕ) (hL : 1 ≤ L) (W S : ℕ) :
    10 * (L + 2) * stepC W S + 4 * opCost W S + 3 * ctlCost ≤ L * gpC W S := by
  unfold gpC stepC; nlinarith
theorem walkLayers_none_runs (hC : C.WellFormed) (hx : xin.length = C.numInputs) (st : St)
    (hwb : WB (wOf C) st) (hLw : st.w LW = C.fieldWidth)
    (h4 : st.w 4 = 4 * C.fieldWidth + 1 + C.numInputs) (m : ℕ) (h13 : st.w 13 = m)
    (hm1 : 1 ≤ m) (hmd : m ≤ C.depth + 1) :
    Runs (C.encode xin) (wOf C) S (walkLayers none) st
      (fun s => s.ia = layerPos C m ∧ KeepW (fun j => 19 ≤ j.val) st s ∧
        s.da = st.da ∧ s.dirty = st.dirty ∧ s.stk = st.stk ∧ WB (wOf C) s)
      (5 * opCost (wOf C) S + ((layerPos C m - layerPos C 1) * gpC (wOf C) S + ctlCost)) := by
  have hW := wOf_ge C
  have hLpos := fw_pos C
  set L := C.fieldWidth with hLdef
  have hWL : wOf C = 8 * L := rfl
  have hlay1 : layerPos C 1 = 4 * L + 1 + C.numInputs := layerPos_one C
  have hmono : ∀ a b, a ≤ b → layerPos C a ≤ layerPos C b := fun a b h => layerPos_mono C h
  have hout : layerPos C (C.depth + 1) = outPos C := rfl
  have hposlt : ∀ p, p ≤ outPos C → p < 2 ^ wOf C := fun p hp => pos_lt C hC p (by omega)
  have hsmall : C.depth + 2 < 2 ^ wOf C := by
    have : C.wireCount + C.depth + 2 < 2 ^ L := fw_bound C
    have : 2 ^ L ≤ 2 ^ wOf C := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hGp := gate_cost_le L hLpos (wOf C) S hWL
  have inner : ∀ lam, 1 ≤ lam → lam ≤ C.depth → ∀ s0 : St, WB (wOf C) s0 →
      s0.w LW = L → (∀ j : Wd, j.val < 19 → s0.w j = st.w j) →
      s0.w 20 = lam → s0.w 22 = C.layerSize lam →
      ∀ s : St, (∃ i, i ≤ C.layerSize lam ∧ s.w 21 = i ∧ s.w 22 = C.layerSize lam ∧
        s.w 20 = lam ∧ s.w 33 = (if i < C.layerSize lam then 1 else 0) ∧
        s.ia = gatePos C lam i ∧ (∀ j : Wd, j.val < 19 → s.w j = st.w j) ∧ s.da = s0.da ∧
        s.dirty = s0.dirty ∧ s.stk = s0.stk ∧ WB (wOf C) s) →
      Runs (C.encode xin) (wOf C) S
        (.loop 33 (seqs [skip, skipGate, .op (.inc 21), .op (.lt 33 21 22)])) s
        (fun s' => s'.ia = gatePos C lam (C.layerSize lam) ∧ s'.w 20 = lam ∧
          (∀ j : Wd, j.val < 19 → s'.w j = st.w j) ∧ s'.da = s0.da ∧ s'.dirty = s0.dirty ∧
          s'.stk = s0.stk ∧ WB (wOf C) s')
        ((gatePos C lam (C.layerSize lam) - s.ia) * gpC (wOf C) S + ctlCost) := by
    intro lam hl hd s0 _ _ _ _ _
    set sz := C.layerSize lam
    refine Runs.loop _ (fun s => sz - s.w 21) (fun s => (gatePos C lam sz - s.ia) * gpC (wOf C) S + ctlCost) ?_ ?_
    · rintro s ⟨i, hi, h21, h22, h20, h33, hia, hk, hda, hdi, hstk, hwbs⟩ h0
      have : ¬ i < sz := by intro h; rw [if_pos h] at h33; omega
      have : i = sz := by omega
      subst this
      exact ⟨⟨hia, h20, hk, hda, hdi, hstk, hwbs⟩, by omega⟩
    · rintro s ⟨i, hi, h21, h22, h20, h33, hia, hk, hda, hdi, hstk, hwbs⟩ h1
      have hisz : i < sz := by
        by_contra h; rw [if_neg h] at h33; omega
      have hLs : s.w LW = L := by rw [hk LW (by decide), hLw]
      refine ⟨opCost (wOf C) S + (skC (wOf C) S L + (opCost (wOf C) S + opCost (wOf C) S)), ?_⟩
      simp only [seqs]
      refine Runs.seq_op trivial ?_
      have hcp : Op.apply (C.encode xin) (wOf C) s (.copy 47 47) = s := by
        simp only [Op.apply]; exact St.set_self s 47
      rw [hcp]
      refine Runs.bind (skipGate_runs C xin hC hx s hwbs hLs lam i hl hd hisz hia)
        (fun s1 ⟨h1ia, h1k, h1da, h1dirty, h1stk, h1wb⟩ => ?_)
      refine Runs.seq_op trivial (Runs.op trivial ?_)
      have k21 : s1.w 21 = i := by rw [h1k 21 (by decide), h21]
      have k22 : s1.w 22 = sz := by rw [h1k 22 (by decide), h22]
      have k20 : s1.w 20 = lam := by rw [h1k 20 (by decide), h20]
      have hi1 : (i + 1) % 2 ^ wOf C = i + 1 := Nat.mod_eq_of_lt (by
        have : C.layerSize lam < 2 ^ L := layerSize_lt C lam
        have : 2 ^ L ≤ 2 ^ wOf C := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
      have hsucc : gatePos C lam (i + 1) = gatePos C lam i + gateLen L (gateAt C ⟨lam, i⟩) :=
        gatePos_succ C lam i hl hisz
      have hle := gatePos_mono C lam (show i + 1 ≤ sz by omega)
      refine ⟨⟨i + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals try (simp [Op.apply, k21, k22, k20, hi1, h1ia, h1da, h1dirty, h1stk, hda, hdi, hstk]; done)
      · intro j hj
        have n33 : j ≠ 33 := fun h => by subst h; simp at hj
        have n21 : j ≠ 21 := fun h => by subst h; simp at hj
        have hj' : ¬ (j = 19 ∨ j = 24 ∨ j = 35 ∨ IsScr j) := by
          rintro (h | h | h | h)
          · subst h; simp at hj
          · subst h; simp at hj
          · subst h; simp at hj
          · unfold IsScr at h; omega
        simp only [Op.apply, St.set_w, n33, n21, if_false]
        rw [h1k j hj', hk j hj]
      · simp only [Op.apply]
        refine wb_set (wb_set h1wb 21 ?_) 33 ?_
        · exact Nat.mod_lt _ (by positivity)
        · have h2W : 2 ≤ 2 ^ wOf C := le_trans (by norm_num)
            (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ wOf C by omega))
          exact lt_of_le_of_lt (ite_le_one le_rfl zero_le_one) (lt_of_lt_of_le one_lt_two h2W)
      · have hw21 : (Op.apply (C.encode xin) (wOf C) (Op.apply (C.encode xin) (wOf C) s1
            (.inc 21)) (.lt 33 21 22)).w 21 = i + 1 := by simp [Op.apply, k21, hi1]
        rw [hw21, h21]; omega
      · have hia2 : (Op.apply (C.encode xin) (wOf C) (Op.apply (C.encode xin) (wOf C) s1
            (.inc 21)) (.lt 33 21 22)).ia = s1.ia := rfl
        rw [hia2, h1ia, hsucc]
        have hg := hGp (gateAt C ⟨lam, i⟩)
        have hsplit : (gatePos C lam sz - gatePos C lam i) * gpC (wOf C) S =
            (gatePos C lam sz - (gatePos C lam i + gateLen L (gateAt C ⟨lam, i⟩))) * gpC (wOf C) S
            + gateLen L (gateAt C ⟨lam, i⟩) * gpC (wOf C) S := by
          have hdiff : gatePos C lam sz - gatePos C lam i =
              (gatePos C lam sz - (gatePos C lam i + gateLen L (gateAt C ⟨lam, i⟩))) +
              gateLen L (gateAt C ⟨lam, i⟩) := by omega
          rw [hdiff, add_mul]
        rw [hia, hsplit]; linarith
  have h2W : 2 ≤ 2 ^ wOf C := le_trans (by norm_num)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ wOf C by omega))
  have hLW : L < wOf C := by omega
  simp only [walkLayers, seqs]
  refine Runs.mono (c := opCost (wOf C) S + ((1 + 2) * opCost (wOf C) S + (opCost (wOf C) S +
    ((layerPos C m - layerPos C 1) * gpC (wOf C) S + ctlCost)))) ?_ (fun _ h => h) (by omega)
  refine Runs.seq_op (o := .setIA 4) trivial (Runs.bind (runs_setc (x := C.encode xin) (W := wOf C)
    (S := S) 20 1 (by omega) _) (fun s0 hs0 => ?_))
  subst hs0
  refine Runs.seq_op trivial ?_
  refine Runs.mono (Runs.loop (fun s => ∃ lam, 1 ≤ lam ∧ lam ≤ m ∧ s.w 20 = lam ∧
      s.w 34 = (if lam < m then 1 else 0) ∧ s.ia = layerPos C lam ∧
      (∀ j : Wd, j.val < 19 → s.w j = st.w j) ∧ s.da = st.da ∧ s.dirty = st.dirty ∧
      s.stk = st.stk ∧ WB (wOf C) s)
    (fun s => m - s.w 20) (fun s => (layerPos C m - s.ia) * gpC (wOf C) S + ctlCost) ?_ ?_ _ ?_)
    (fun _ h => h) (le_of_eq ?_)
  · rintro s ⟨lam, h1, h2, h20, h34, hia, hk, hda, hdi, hstk, hwbs⟩ h0
    have : ¬ lam < m := by intro h; rw [if_pos h] at h34; omega
    have : lam = m := by omega
    subst this
    exact ⟨⟨hia, fun j hj => hk j (by omega), hda, hdi, hstk, hwbs⟩, le_add_self⟩
  · rintro s ⟨lam, h1, h2, h20, h34, hia, hk, hda, hdi, hstk, hwbs⟩ h1'
    have hlm : lam < m := by by_contra h; rw [if_neg h] at h34; omega
    have hld : lam ≤ C.depth := by omega
    set sz := C.layerSize lam with hsz
    have hLs : s.w LW = L := by rw [hk LW (by decide), hLw]
    have hg0 : gatePos C lam 0 = layerPos C lam + L := gatePos_zero C lam
    have hgs : layerPos C (lam + 1) = gatePos C lam sz := layerPos_succ C lam h1 hld
    have hmono1 := hmono (lam + 1) m (by omega)
    have hgm := gatePos_mono C lam (Nat.zero_le sz)
    have hpo := hmono m (C.depth + 1) hmd
    refine ⟨10 * (L + 2) * stepC (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
      (((gatePos C lam sz - (layerPos C lam + L)) * gpC (wOf C) S + ctlCost) +
      (opCost (wOf C) S + opCost (wOf C) S)))), ?_⟩
    refine Runs.bind (readField_runsW C xin 22 (by decide) (by decide) s hwbs L hLs hLW
      (by rw [hia]; have := hposlt (layerPos C lam + L) (by omega); omega))
      (fun s1 ⟨h1d, h1k, h1ia, h1da, h1dirty, h1stk, h1wb⟩ => ?_)
    rw [hia, enc_layerSize C xin hC hx lam h1 hld] at h1d
    have hia1 : (Op.apply (C.encode xin) (wOf C) (Op.apply (C.encode xin) (wOf C) s1 (.zero 21))
        (.lt 33 21 22)).ia = layerPos C lam + L := by
      show s1.ia = _; rw [h1ia, hia]
    refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.bind (Runs.mono
      (inner lam h1 hld s1 h1wb ?_ ?_ ?_ ?_ _ ?_) (fun _ h => h) (le_of_eq (by rw [hia1])))
      (fun s2 ⟨h2ia, h220, h2k, h2da, h2dirty, h2stk, h2wb⟩ => ?_)))
    · rw [h1k LW (by decide), hLs]
    · intro j hj
      rw [h1k j (fun h => h.elim (fun e => by subst e; exact absurd hj (by decide)) (fun e => by unfold IsScr at e; omega)), hk j hj]
    · rw [h1k 20 (by decide), h20]
    · exact h1d
    · have hW4 : 4 ≤ wOf C := by omega
      refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
      · simp [Op.apply]
      · simp [Op.apply, h1d]
      · simp [Op.apply, h1k 20 (by decide), h20]
      · simp [Op.apply, h1d]
      · rw [hia1, hg0]
      · intro j hj
        have n33 : j ≠ 33 := fun e => by subst e; exact absurd hj (by decide)
        have n21 : j ≠ 21 := fun e => by subst e; exact absurd hj (by decide)
        simp only [Op.apply, St.set_w, n33, n21, if_false]
        rw [h1k j (fun h => h.elim (fun e => by subst e; exact absurd hj (by decide))
          (fun e => by unfold IsScr at e; omega)), hk j hj]
      · exact op_wb (x := C.encode xin) (S := S) hW4 (.lt 33 21 22) trivial
          (op_wb (x := C.encode xin) (S := S) hW4 (.zero 21) trivial h1wb)
    · have hW4 : 4 ≤ wOf C := by omega
      refine Runs.seq_op trivial (Runs.op trivial ?_)
      have h213 : s2.w 13 = m := by rw [h2k 13 (by decide), h13]
      have hl1 : (lam + 1) % 2 ^ wOf C = lam + 1 := Nat.mod_eq_of_lt (by omega)
      have hw20 : (Op.apply (C.encode xin) (wOf C) (Op.apply (C.encode xin) (wOf C) s2 (.inc 20))
          (.lt 34 20 13)).w 20 = lam + 1 := by simp [Op.apply, h220, hl1]
      have hia3 : (Op.apply (C.encode xin) (wOf C) (Op.apply (C.encode xin) (wOf C) s2 (.inc 20))
          (.lt 34 20 13)).ia = layerPos C (lam + 1) := by show s2.ia = _; rw [h2ia, hgs]
      refine ⟨⟨lam + 1, by omega, by omega, hw20, ?_, hia3, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [Op.apply, h220, hl1, h213]
      · intro j hj
        have n34 : j ≠ 34 := fun e => by subst e; exact absurd hj (by decide)
        have n20 : j ≠ 20 := fun e => by subst e; exact absurd hj (by decide)
        simp only [Op.apply, St.set_w, n34, n20, if_false]
        exact h2k j hj
      · show s2.da = st.da; rw [h2da, h1da, hda]
      · show s2.dirty = st.dirty; rw [h2dirty, h1dirty, hdi]
      · show s2.stk = st.stk; rw [h2stk, h1stk, hstk]
      · exact op_wb (x := C.encode xin) (S := S) hW4 (.lt 34 20 13) trivial
          (op_wb (x := C.encode xin) (S := S) hW4 (.inc 20) trivial h2wb)
      · rw [hw20, h20]; omega
      · rw [hia3, hia]
        have hP : layerPos C lam + L ≤ gatePos C lam sz := by rw [← hg0]; exact hgm
        have hsplit : (layerPos C m - layerPos C lam) * gpC (wOf C) S =
            (layerPos C m - layerPos C (lam + 1)) * gpC (wOf C) S +
            (gatePos C lam sz - (layerPos C lam + L)) * gpC (wOf C) S + L * gpC (wOf C) S := by
          have hdiff : layerPos C m - layerPos C lam = (layerPos C m - layerPos C (lam + 1)) +
              (gatePos C lam sz - (layerPos C lam + L)) + L := by rw [hgs] at hmono1 ⊢; omega
          rw [hdiff, add_mul, add_mul]
        rw [hsplit]
        have hkey := hdr_cost_le L hLpos (wOf C) S
        linarith
  · have hW4 : 4 ≤ wOf C := by omega
    refine ⟨1, le_rfl, hm1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (simp [Op.apply, h13, h4, hlay1]; done)
    · intro j hj
      have n34 : j ≠ 34 := fun e => by subst e; exact absurd hj (by decide)
      have n20 : j ≠ 20 := fun e => by subst e; exact absurd hj (by decide)
      simp [Op.apply, n34, n20]
    · exact op_wb (x := C.encode xin) (S := S) hW4 (.lt 34 20 13) trivial
        (wb_set (op_wb (x := C.encode xin) (S := S) hW4 (.setIA 4) trivial hwb) 20 (lt_of_lt_of_le one_lt_two h2W))
  · simp [Op.apply, h4, hlay1]
end F7
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
theorem Runs.gen {x : List Bool} {W S : ℕ} {P : Prog} {st : St} {R : St → Prop} {c : ℕ}
    (h : ∀ s, s = st → Runs x W S P s R c) : Runs x W S P st R c := h st rfl
theorem dec_eq (k P : ℕ) (hk : k + 1 < P) : (k + 1 + (P - 1)) % P = k := by
  have : k + 1 + (P - 1) = k + P := by omega
  rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
theorem shl_eq (L k W : ℕ) (h : L - k < W) (hk : k + 1 ≤ L) :
    2 * 2 ^ (L - (k + 1)) % 2 ^ W = 2 ^ (L - k) := by
  have : 2 * 2 ^ (L - (k + 1)) = 2 ^ (L - k) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
def setupCost (C : SymCircuit) (S : ℕ) : ℕ :=
  25 * opCost (wOf C) S + 3 * (10 * (C.fieldWidth + 2) * stepC (wOf C) S) +
    C.fieldWidth * (3 * opCost (wOf C) S + ctlCost) + ctlCost +
    3 * (10 * (wOf C + 2) * stepC (wOf C) S) +
    ((layerPos C (C.depth + 1) - layerPos C 1) * gpC (wOf C) S + ctlCost)
theorem setup_cost_aux (L W A P o ct : ℕ) (hW : W = 8 * L) (_hL : 1 ≤ L) (hA : 1 ≤ A)
    (hP : P ≤ 8 * L * (A + 1)) :
    25 * o + 3 * (10 * (L + 2) * (o + ct)) + L * (3 * o + ct) + ct + 3 * (10 * (W + 2) * (o + ct))
      + (P * (140 * (o + ct)) + ct) ≤ 2000 * (W + 2) * A * (o + ct) := by
  have h1 : 25 * o + 3 * (10 * (L + 2) * (o + ct)) + L * (3 * o + ct) + ct +
      3 * (10 * (W + 2) * (o + ct)) + (P * (140 * (o + ct)) + ct) ≤
      (27 + 30 * (L + 2) + 3 * L + 30 * (W + 2) + 140 * P) * (o + ct) := by
    nlinarith [Nat.zero_le (L * o), Nat.zero_le (L * ct), Nat.zero_le (W * o),
      Nat.zero_le (W * ct), Nat.zero_le (P * o), Nat.zero_le (P * ct)]
  have h2 : 27 + 30 * (L + 2) + 3 * L + 30 * (W + 2) + 140 * P ≤ 2000 * (W + 2) * A := by
    subst hW; nlinarith
  exact h1.trans (Nat.mul_le_mul_right _ h2)
theorem setupCost_le (hC : C.WellFormed) : setupCost C S ≤ stepBound C (wOf C) S := by
  have hL := fw_pos C
  have hP : layerPos C (C.depth + 1) - layerPos C 1 ≤
      8 * C.fieldWidth * (C.wireCount + C.depth + 1 + 1) := by
    have := outPos_bound C hC
    have e : C.wireCount + C.depth + 1 + 1 = C.wireCount + C.depth + 2 := by ring
    rw [e]; unfold outPos at this; omega
  have := setup_cost_aux C.fieldWidth (wOf C) (C.wireCount + C.depth + 1)
    (layerPos C (C.depth + 1) - layerPos C 1) (opCost (wOf C) S) ctlCost rfl hL (by omega) hP
  unfold setupCost stepBound gpC stepC
  linarith
theorem setupCtx_runs (hC : C.WellFormed) (hx : xin.length = C.numInputs) (z : List Bool)
    (hz : z.length = capacity C.wireCount C.depth) :
    Runs (C.encode xin) (wOf C) S setupCtx (St.init C.fieldWidth z)
      (fun s => Ctx C xin (wOf C) s ∧ s.dirty = z ∧ s.stk = []) (setupCost C S) := by
  have hW := wOf_ge C
  have hW4 : 4 ≤ wOf C := by omega
  have hLpos := fw_pos C
  have hfw := fw_bound C
  have hhdr := enc_header C xin
  set L := C.fieldWidth with hLdef
  have hWL : wOf C = 8 * L := rfl
  have hLW : L < wOf C := by omega
  have hlay1 : layerPos C 1 = 4 * L + 1 + C.numInputs := layerPos_one C
  have hout : layerPos C (C.depth + 1) = outPos C := rfl
  have hposlt : ∀ p, p ≤ outPos C → p < 2 ^ wOf C := fun p hp => pos_lt C hC p (by omega)
  have h1o := layerPos_mono C (show 1 ≤ C.depth + 1 by omega)
  have hBW : 2 ^ L ≤ 2 ^ wOf C := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcap : hBase L C.depth ≤ capacity C.wireCount C.depth := by
    unfold capacity; rw [capL_eq, ← hLdef]; omega
  have hcapl := capacity_lt C
  have hHB : 2 ^ L * (C.depth + 1) * (C.depth + 1) ≤ L * (2 ^ L * (C.depth + 1) * (C.depth + 1)) :=
    Nat.le_mul_of_pos_left _ hLpos
  have hHB2 : 2 ^ L * (C.depth + 1) ≤ 2 ^ L * (C.depth + 1) * (C.depth + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hHlt : hBase L C.depth < 2 ^ wOf C := lt_of_le_of_lt hcap hcapl
  have hH : hBase L C.depth = 2 ^ L + L * (2 ^ L * (C.depth + 1) * (C.depth + 1)) := rfl
  have h2W : 2 ≤ 2 ^ wOf C := le_trans (by norm_num)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ wOf C by omega))
  have hL2 : L < 2 ^ L := Nat.lt_two_pow_self
  have hwb0 : WB (wOf C) (St.init L z) := by
    refine ⟨fun i => by simp [St.init], by simp [St.init]; omega, by simp [St.init], by simp [St.init]⟩
  simp only [setupCtx, seqs]
  refine Runs.mono (c := opCost (wOf C) S + (opCost (wOf C) S +
    (10 * (L + 2) * stepC (wOf C) S + (10 * (L + 2) * stepC (wOf C) S +
    (10 * (L + 2) * stepC (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
    (opCost (wOf C) S + ((1 + 2) * opCost (wOf C) S + ((1 + 2) * opCost (wOf C) S +
    (opCost (wOf C) S + (opCost (wOf C) S +
    ((L * (opCost (wOf C) S + (opCost (wOf C) S + opCost (wOf C) S) + ctlCost) + ctlCost) +
    (opCost (wOf C) S + (opCost (wOf C) S + (10 * (wOf C + 2) * stepC (wOf C) S +
    (opCost (wOf C) S + (10 * (wOf C + 2) * stepC (wOf C) S +
    (10 * (wOf C + 2) * stepC (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
    ((5 * opCost (wOf C) S + ((layerPos C (C.depth + 1) - layerPos C 1) * gpC (wOf C) S +
      ctlCost)) + opCost (wOf C) S))))))))))))))))))))))
    ?_ (fun _ h => h) (by unfold setupCost; rw [← hLdef]; ring_nf; omega)
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun a ha => ?_))
  have ha0 : a.w LW = L := by rw [ha]; simp [Op.apply, St.init]
  have haia : a.ia = L + 1 := by
    rw [ha]; show (L + 1) % 2 ^ wOf C = _; exact Nat.mod_eq_of_lt (hposlt _ (by omega))
  have hawb : WB (wOf C) a := by
    rw [ha]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hwb0)
  have hada : a.da = 0 := by rw [ha]; rfl
  have hadi : a.dirty = z := by rw [ha]; rfl
  have hastk : a.stk = [] := by rw [ha]; rfl
  refine Runs.bind (readField_runsW C xin 1 (by decide) (by decide) a hawb L ha0 hLW
    (by rw [haia]; exact hposlt _ (by omega)))
    (fun b1 ⟨h1d, h1k, h1ia, h1da, h1dirty, h1stk, h1wb⟩ => ?_)
  rw [haia, hhdr.1] at h1d
  have hb10 : b1.w LW = L := by rw [h1k LW (by decide), ha0]
  refine Runs.bind (readField_runsW C xin 2 (by decide) (by decide) b1 h1wb L hb10 hLW
    (by rw [h1ia, haia]; exact hposlt _ (by omega)))
    (fun b2 ⟨h2d, h2k, h2ia, h2da, h2dirty, h2stk, h2wb⟩ => ?_)
  rw [h1ia, haia, show L + 1 + L = 2 * L + 1 by ring, hhdr.2.1] at h2d
  have hb20 : b2.w LW = L := by rw [h2k LW (by decide), hb10]
  refine Runs.bind (readField_runsW C xin 3 (by decide) (by decide) b2 h2wb L hb20 hLW
    (by rw [h2ia, h1ia, haia]; exact hposlt _ (by omega)))
    (fun b3 ⟨h3d, h3k, h3ia, h3da, h3dirty, h3stk, h3wb⟩ => ?_)
  rw [h2ia, h1ia, haia, show L + 1 + L + L = 3 * L + 1 by ring, hhdr.2.2] at h3d
  have hb3ia : b3.ia = 4 * L + 1 := by rw [h3ia, h2ia, h1ia, haia]; ring
  have hb30 : b3.w LW = L := by rw [h3k LW (by decide), hb20]
  have hb31 : b3.w 1 = C.numInputs := by rw [h3k 1 (by decide), h2k 1 (by decide), h1d]
  have hb32 : b3.w 2 = C.depth := by rw [h3k 2 (by decide), h2d]
  have hb3da : b3.da = 0 := by rw [h3da, h2da, h1da, hada]
  have hb3di : b3.dirty = z := by rw [h3dirty, h2dirty, h1dirty, hadi]
  have hb3stk : b3.stk = [] := by rw [h3stk, h2stk, h1stk, hastk]
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun c hc => ?_)))
  have hn4 : (4 * L + 1 + C.numInputs) % 2 ^ wOf C = 4 * L + 1 + C.numInputs :=
    Nat.mod_eq_of_lt (hposlt _ (by omega))
  have hcwb : WB (wOf C) c := by
    rw [hc]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (op_wb (x := C.encode xin) (S := S) hW4 _ trivial h3wb))
  refine Runs.bind (runs_setc (x := C.encode xin) (W := wOf C) (S := S) oneW 1 (by omega) c)
    (fun c1 hc1 => ?_)
  refine Runs.bind (runs_setc (x := C.encode xin) (W := wOf C) (S := S) P2W 1 (by omega) c1)
    (fun c2 hc2 => ?_)
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun u hu => ?_))
  have hu0 : u.w 0 = L := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]; exact hb30
  have hu1 : u.w 1 = C.numInputs := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]; exact hb31
  have hu2 : u.w 2 = C.depth := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]; exact hb32
  have hu3 : u.w 3 = C.outputs.length := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]; exact h3d
  have hu4 : u.w 4 = 4 * L + 1 + C.numInputs := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW, hb3ia, hb31]; exact hn4
  have hu7 : u.w 7 = L := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]; exact hb30
  have hu12 : u.w 12 = 1 := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]
  have hu8 : u.w 8 = 1 := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]
  have hu35 : u.w 35 = L := by
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW]; exact hb30
  have hu34 : u.w 34 = (if L = 0 then 0 else 1) := by
    have hb30' : b3.w 0 = L := hb30
    rw [hu, hc2, hc1, hc]; simp [Op.apply, LW, KW, P2W, oneW, hb30']
  have huia : u.ia = 4 * L + 1 := by rw [hu, hc2, hc1, hc]; exact hb3ia
  have huda : u.da = 0 := by rw [hu, hc2, hc1, hc]; exact hb3da
  have hudi : u.dirty = z := by rw [hu, hc2, hc1, hc]; exact hb3di
  have hustk : u.stk = [] := by rw [hu, hc2, hc1, hc]; exact hb3stk
  have huwb : WB (wOf C) u := by
    rw [hu, hc2, hc1]
    exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (wb_set (wb_set hcwb _ (by omega)) _ (by omega)))
  have hloop : Runs (C.encode xin) (wOf C) S
      (.loop 34 ((Prog.op (Op.shl P2W P2W)).seq ((Prog.op (Op.dec 35)).seq (Prog.op (Op.nez 34 35)))))
      u (fun s => KeepW (fun j => j = 8 ∨ j = 34 ∨ j = 35) u s ∧ s.w 8 = 2 ^ L ∧ s.ia = u.ia ∧
        s.da = u.da ∧ s.dirty = u.dirty ∧ s.stk = u.stk ∧ WB (wOf C) s)
      (L * (opCost (wOf C) S + (opCost (wOf C) S + opCost (wOf C) S) + ctlCost) + ctlCost) := by
    have := Runs.loop (x := C.encode xin) (W := wOf C) (S := S) (k := 34)
      (P := (Prog.op (Op.shl P2W P2W)).seq ((Prog.op (Op.dec 35)).seq (Prog.op (Op.nez 34 35))))
      (R := fun s => KeepW (fun j => j = 8 ∨ j = 34 ∨ j = 35) u s ∧ s.w 8 = 2 ^ L ∧ s.ia = u.ia ∧
        s.da = u.da ∧ s.dirty = u.dirty ∧ s.stk = u.stk ∧ WB (wOf C) s)
      (fun s => KeepW (fun j => j = 8 ∨ j = 34 ∨ j = 35) u s ∧ ∃ k, k ≤ L ∧ s.w 35 = k ∧
        s.w 8 = 2 ^ (L - k) ∧ s.w 34 = (if k = 0 then 0 else 1) ∧ s.ia = u.ia ∧ s.da = u.da ∧
        s.dirty = u.dirty ∧ s.stk = u.stk ∧ WB (wOf C) s)
      (fun s => s.w 35)
      (fun s => s.w 35 * (opCost (wOf C) S + (opCost (wOf C) S + opCost (wOf C) S) + ctlCost) +
        ctlCost) ?_ ?_ u ⟨fun j _ => rfl, L, le_rfl, hu35, by simp [hu8], hu34, rfl, rfl, rfl, rfl,
          huwb⟩
    · exact Runs.mono this (fun _ h => h) (le_of_eq (by simp only [hu35]))
    · rintro s ⟨hk, k, hkL, h35, h8, h34, hia, hda, hdi, hstk, hwbs⟩ h0
      have : k = 0 := by
        by_contra hne; rw [if_neg hne] at h34; omega
      subst this
      exact ⟨⟨hk, by simpa using h8, hia, hda, hdi, hstk, hwbs⟩, Nat.le_add_left _ _⟩
    · rintro s ⟨hk, k, hkL, h35, h8, h34, hia, hda, hdi, hstk, hwbs⟩ h1
      have hk0 : k ≠ 0 := by
        intro he; rw [if_pos he] at h34; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hdec := dec_eq k' (2 ^ wOf C) (by omega)
      have hshl := shl_eq L k' (wOf C) (by omega) (by omega)
      refine ⟨opCost (wOf C) S + (opCost (wOf C) S + opCost (wOf C) S),
        Runs.seq_op trivial (Runs.seq_op trivial (Runs.op trivial ?_))⟩
      refine ⟨⟨?_, k', by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro j hj
        have n8 : j ≠ 8 := fun e => hj (Or.inl e)
        have n34 : j ≠ 34 := fun e => hj (Or.inr (Or.inl e))
        have n35 : j ≠ 35 := fun e => hj (Or.inr (Or.inr e))
        simp only [Op.apply, St.set_w, P2W, n8, n34, n35, if_false]
        exact hk j hj
      · simp [Op.apply, P2W, h35, hdec]
      · simp [Op.apply, P2W, h8, hshl]
      · simp [Op.apply, P2W, h35, hdec]
      · simp [Op.apply, hia]
      · simp [Op.apply, hda]
      · simp [Op.apply, hdi]
      · simp [Op.apply, hstk]
      · exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
          (op_wb (x := C.encode xin) (S := S) hW4 _ trivial
          (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hwbs))
      · simp [Op.apply, P2W, h35, hdec]
      · simp only [Op.apply, St.set_w, P2W]
        simp [h35, hdec]
        ring_nf; omega
  refine Runs.bind hloop (fun v ⟨hvk, hv8, hvia, hvda, hvdi, hvstk, hvwb⟩ => ?_)
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun v1 hv1 => ?_))
  have hd1 : (C.depth + 1) % 2 ^ wOf C = C.depth + 1 := Nat.mod_eq_of_lt (by omega)
  have hv2 : v.w 2 = C.depth := by rw [hvk 2 (by decide), hu2]
  have hv1k : ∀ j : Wd, j ≠ 35 → v1.w j = v.w j := by
    intro j hj; rw [hv1]; simp [Op.apply, hj]
  have hv135 : v1.w 35 = C.depth + 1 := by rw [hv1]; simp [Op.apply, hv2, hd1]
  have hv18 : v1.w 8 = 2 ^ L := by rw [hv1k 8 (by decide), hv8]
  have hv18P : v1.w P2W = 2 ^ L := hv18
  have hv1wb : WB (wOf C) v1 := by
    rw [hv1]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hvwb)
  refine Runs.bind (mulW_runsW C xin 9 P2W 35 (by decide) (by decide) v1 hv1wb
    (by rw [hv18P, hv135]; omega))
    (fun m1 ⟨hm1d, hm1k, hm1ia, hm1da, hm1dirty, hm1stk, hm1wb⟩ => ?_)
  rw [hv18P, hv135] at hm1d
  refine Runs.seq_op trivial (Runs.gen fun m1c hm1c => ?_)
  have hm1ck : ∀ j : Wd, j ≠ 10 → m1c.w j = m1.w j := by
    intro j hj; rw [hm1c]; simp [Op.apply, hj]
  have hm1c10 : m1c.w 10 = 2 ^ L := by
    rw [hm1c]; simp [Op.apply, P2W]; rw [hm1k 8 (by decide), hv18]
  have hm1cwb : WB (wOf C) m1c := by
    rw [hm1c]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial hm1wb
  have hm1c9 : m1c.w 9 = 2 ^ L * (C.depth + 1) := by rw [hm1ck 9 (by decide), hm1d]
  have hm1c35 : m1c.w 35 = C.depth + 1 := by
    rw [hm1ck 35 (by decide), hm1k 35 (by decide), hv135]
  refine Runs.bind (mulW_runsW C xin 33 9 35 (by decide) (by decide) m1c hm1cwb
    (by rw [hm1c9, hm1c35]; omega))
    (fun m2 ⟨hm2d, hm2k, hm2ia, hm2da, hm2dirty, hm2stk, hm2wb⟩ => ?_)
  rw [hm1c9, hm1c35] at hm2d
  have hm27 : m2.w KW = L := by
    show m2.w 7 = L
    rw [hm2k 7 (by decide), hm1ck 7 (by decide), hm1k 7 (by decide), hv1k 7 (by decide),
      hvk 7 (by decide), hu7]
  refine Runs.bind (mulW_runsW C xin 32 KW 33 (by decide) (by decide) m2 hm2wb
    (by rw [hm27, hm2d]; omega))
    (fun m3 ⟨hm3d, hm3k, hm3ia, hm3da, hm3dirty, hm3stk, hm3wb⟩ => ?_)
  rw [hm27, hm2d] at hm3d
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun q hq => ?_))
  have keep : ∀ j : Wd, j.val < 19 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 13 →
      q.w j = u.w j := by
    intro j hj n8 n9 n10 n11 n13
    have n32 : j ≠ 32 := fun e => by subst e; exact absurd hj (by decide)
    have n33 : j ≠ 33 := fun e => by subst e; exact absurd hj (by decide)
    have n34 : j ≠ 34 := fun e => by subst e; exact absurd hj (by decide)
    have n35 : j ≠ 35 := fun e => by subst e; exact absurd hj (by decide)
    have nS : ¬ IsScr j := by unfold IsScr; omega
    rw [hq]; simp only [Op.apply, St.set_w, n11, n13, if_false]
    rw [hm3k j (fun h => h.elim n32 nS), hm2k j (fun h => h.elim n33 nS), hm1ck j n10,
      hm1k j (fun h => h.elim n9 nS), hv1k j n35,
      hvk j (fun h => h.elim n8 (fun h => h.elim n34 n35))]
  have hq10 : m3.w 10 = 2 ^ L := by
    rw [hm3k 10 (by decide), hm2k 10 (by decide), hm1c10]
  have hq11 : q.w 11 = hBase L C.depth := by
    rw [hq]; simp [Op.apply, oneW, hq10, hm3d]
    rw [Nat.mod_eq_of_lt (by rw [← hH]; exact hHlt), hH]
  have hq2 : m3.w 2 = C.depth := by
    rw [hm3k 2 (by decide), hm2k 2 (by decide), hm1ck 2 (by decide), hm1k 2 (by decide),
      hv1k 2 (by decide), hv2]
  have hq12 : m3.w 12 = 1 := by
    rw [hm3k 12 (by decide), hm2k 12 (by decide), hm1ck 12 (by decide), hm1k 12 (by decide),
      hv1k 12 (by decide), hvk 12 (by decide), hu12]
  have hq13 : q.w 13 = C.depth + 1 := by
    rw [hq]; simp [Op.apply, oneW, hq2, hq12, hd1]
  have hq9 : q.w 9 = 2 ^ L * (C.depth + 1) := by
    rw [hq]; simp [Op.apply]; rw [hm3k 9 (by decide), hm2k 9 (by decide), hm1c9]
  have hq10' : q.w 10 = 2 ^ L := by rw [hq]; simp [Op.apply]; exact hq10
  have hq8 : q.w 8 = 2 ^ L := by
    rw [hq]; simp [Op.apply]
    rw [hm3k 8 (by decide), hm2k 8 (by decide), hm1ck 8 (by decide), hm1k 8 (by decide), hv18]
  have hqia : q.ia = 4 * L + 1 := by
    rw [hq]; show m3.ia = _
    rw [hm3ia, hm2ia, show m1c.ia = m1.ia by rw [hm1c]; rfl, hm1ia,
      show v1.ia = v.ia by rw [hv1]; rfl, hvia, huia]
  have hqda : q.da = 0 := by
    rw [hq]; show m3.da = _
    rw [hm3da, hm2da, show m1c.da = m1.da by rw [hm1c]; rfl, hm1da,
      show v1.da = v.da by rw [hv1]; rfl, hvda, huda]
  have hqdi : q.dirty = z := by
    rw [hq]; show m3.dirty = _
    rw [hm3dirty, hm2dirty, show m1c.dirty = m1.dirty by rw [hm1c]; rfl, hm1dirty,
      show v1.dirty = v.dirty by rw [hv1]; rfl, hvdi, hudi]
  have hqstk : q.stk = [] := by
    rw [hq]; show m3.stk = _
    rw [hm3stk, hm2stk, show m1c.stk = m1.stk by rw [hm1c]; rfl, hm1stk,
      show v1.stk = v.stk by rw [hv1]; rfl, hvstk, hustk]
  have hqwb : WB (wOf C) q := by
    rw [hq]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
      (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hm3wb)
  have hq0 : q.w LW = L := by rw [keep LW (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]; exact hu0
  have hq4 : q.w 4 = 4 * L + 1 + C.numInputs := by
    rw [keep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hu4
  refine Runs.bind (walkLayers_none_runs C xin hC hx q hqwb hq0 hq4 (C.depth + 1) hq13
    (by omega) le_rfl) (fun r ⟨hria, hrk, hrda, hrdi, hrstk, hrwb⟩ => ?_)
  refine Runs.op trivial ?_
  have hr : ∀ j : Wd, j.val < 19 → r.w j = q.w j := fun j hj => hrk j (by omega)
  have hfin : ∀ j : Wd, j ≠ 5 → (Op.apply (C.encode xin) (wOf C) r (.getIA 5)).w j = r.w j := by
    intro j hj; simp [Op.apply, hj]
  have hk' : ∀ j : Wd, j.val < 19 → j ≠ 5 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 13 →
      (Op.apply (C.encode xin) (wOf C) r (.getIA 5)).w j = u.w j := by
    intro j hj n5 n8 n9 n10 n11 n13
    rw [hfin j n5, hr j hj, keep j hj n8 n9 n10 n11 n13]
  refine ⟨⟨hC, hx, rfl, fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · exact (op_wb (x := C.encode xin) (S := S) hW4 (.getIA 5) trivial hrwb).1 i
  · exact (op_wb (x := C.encode xin) (S := S) hW4 (.getIA 5) trivial hrwb).2.1
  · exact (op_wb (x := C.encode xin) (S := S) hW4 (.getIA 5) trivial hrwb).2.2.1
  · show r.dirty.length = _; rw [hrdi, hqdi, hz]
  · rw [hk' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu0
  · rw [hk' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu1
  · rw [hk' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu2
  · rw [hk' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu3
  · rw [hk' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu4
  · simp [Op.apply, hria, outPos]
  · rw [hk' 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu7
  · rw [hfin 8 (by decide), hr 8 (by decide), hq8]
  · rw [hfin 9 (by decide), hr 9 (by decide), hq9]
  · rw [hfin 10 (by decide), hr 10 (by decide), hq10']
  · rw [hfin 11 (by decide), hr 11 (by decide), hq11]
  · rw [hk' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hu12
  · show r.dirty = z; rw [hrdi, hqdi]
  · show r.stk = []; rw [hrstk, hqstk]
end F7
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
theorem xorPrefix_length : ∀ (l D : List Bool), (xorPrefix l D).length = D.length
  | [], D => by simp [xorPrefix]
  | _ :: _, [] => by simp [xorPrefix]
  | o :: os, t :: D => by simp [xorPrefix, xorPrefix_length os D]
theorem xorPrefix_getD_ge : ∀ (l D : List Bool) (p : ℕ), l.length ≤ p →
    (xorPrefix l D).getD p false = D.getD p false
  | [], D, p, _ => by simp [xorPrefix]
  | _ :: _, [], p, _ => by simp [xorPrefix]
  | o :: os, t :: D, p, h => by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by simp at h; omega⟩
    simp only [xorPrefix, List.getD_cons_succ]
    exact xorPrefix_getD_ge os D p' (by simp at h; omega)
theorem xorPrefix_take_succ : ∀ (B D : List Bool) (k : ℕ), k < B.length → k < D.length →
    xorPrefix (B.take (k + 1)) D =
      (xorPrefix (B.take k) D).set k (xor (D.getD k false) (B.getD k false))
  | [], _, k, h, _ => by simp at h
  | _ :: _, [], k, _, h => by simp at h
  | b :: B, t :: D, 0, _, _ => by simp [xorPrefix]
  | b :: B, t :: D, k + 1, h1, h2 => by
    simp only [List.take_succ_cons, xorPrefix, List.set_cons_succ, List.getD_cons_succ]
    rw [xorPrefix_take_succ B D k (by simp at h1; omega) (by simp at h2; omega)]
theorem lsb_eq (D : List Bool) (a L : ℕ) (hL : 1 ≤ L) :
    decide (regVal D a L % 2 = 1) = D.getD a false := by
  have h := regVal_testBit D a L 0
  rw [Nat.testBit_zero] at h
  rw [h]; simp [show 0 < L by omega]
theorem xor_bits (a c : Bool) :
    decide (((if a then 1 else 0 : ℕ) ^^^ (if c then 1 else 0 : ℕ)) % 2 = 1) = xor a c := by
  cases a <;> cases c <;> decide
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
theorem ctx_of_keep {st s : St} (h : Ctx C xin (wOf C) st) (hk : KeepW (fun j => 19 ≤ j.val) st s)
    (hwb : (∀ i, s.w i < 2 ^ wOf C) ∧ s.ia < 2 ^ wOf C ∧ s.da < 2 ^ wOf C) (hlen : s.dirty.length = st.dirty.length) : Ctx C xin (wOf C) s := by
  have e : ∀ j : Wd, j.val < 19 → s.w j = st.w j := fun j hj => hk j (by omega)
  obtain ⟨wf, xlen, W_eq, _, _, _, dlen, w0, w1, w2, w3, w4, w5, w7, w8, w9, w10, w11, w12⟩ := h
  exact ⟨wf, xlen, W_eq, hwb.1, hwb.2.1, hwb.2.2, hlen.trans dlen,
    (e 0 (by decide)).trans w0, (e 1 (by decide)).trans w1, (e 2 (by decide)).trans w2,
    (e 3 (by decide)).trans w3, (e 4 (by decide)).trans w4, (e 5 (by decide)).trans w5,
    (e 7 (by decide)).trans w7, (e 8 (by decide)).trans w8, (e 9 (by decide)).trans w9,
    (e 10 (by decide)).trans w10, (e 11 (by decide)).trans w11, (e 12 (by decide)).trans w12⟩
theorem raddrP_runs (hC : C.WellFormed) (st : St) (hctx : Ctx C xin (wOf C) st)
    (hwb : WB (wOf C) st)
    (v : NodeRef) (hv : InLayout C (.out v C.depth)) (h28 : st.w 28 = v.layer)
    (h29 : st.w 29 = v.index) :
    Runs (C.encode xin) (wOf C) S (raddrP 30 28 29 2) st
      (fun s => s.w 30 = rAddr C.fieldWidth C.depth v C.depth ∧
        KeepW (fun j => j = 19 ∨ j = 30 ∨ j = 35 ∨ IsScr j) st s ∧ s.ia = st.ia ∧ s.da = st.da ∧
        s.dirty = st.dirty ∧ s.stk = st.stk ∧ WB (wOf C) s)
      (10 * (wOf C + 2) * stepC (wOf C) S + (opCost (wOf C) S +
        (10 * (wOf C + 2) * stepC (wOf C) S + (opCost (wOf C) S +
        (10 * (wOf C + 2) * stepC (wOf C) S + opCost (wOf C) S))))) := by
  have hW := wOf_ge C
  have hW4 : 4 ≤ wOf C := by omega
  have hLpos := fw_pos C
  have hend := out_addr_end C v C.depth hv
  have hcap : hBase C.fieldWidth C.depth ≤ capacity C.wireCount C.depth := by
    unfold capacity; rw [capL_eq]; omega
  have hHlt : hBase C.fieldWidth C.depth < 2 ^ wOf C := lt_of_le_of_lt hcap (capacity_lt C)
  have hP2 : st.w P2W = 2 ^ C.fieldWidth := hctx.w8
  have h9 : st.w 9 = 2 ^ C.fieldWidth * (C.depth + 1) := hctx.w9
  have h7 : st.w 7 = C.fieldWidth := hctx.w7
  have h10 : st.w 10 = 2 ^ C.fieldWidth := hctx.w10
  have h2 : st.w 2 = C.depth := hctx.w2
  unfold rAddr at hend ⊢
  have hslot : rSlot C.fieldWidth C.depth v C.depth =
      2 ^ C.fieldWidth * v.layer + v.index + 2 ^ C.fieldWidth * (C.depth + 1) * C.depth := by
    unfold rSlot; ring
  generalize C.fieldWidth = L at *
  generalize rSlot L C.depth v C.depth = slot at *
  subst hslot
  have hLs : 2 ^ L * v.layer + v.index + 2 ^ L * (C.depth + 1) * C.depth ≤
      L * (2 ^ L * v.layer + v.index + 2 ^ L * (C.depth + 1) * C.depth) :=
    Nat.le_mul_of_pos_left _ hLpos
  have hlt : 2 ^ L + L * (2 ^ L * v.layer + v.index + 2 ^ L * (C.depth + 1) * C.depth) <
      2 ^ wOf C := by omega
  simp only [raddrP, seqs]
  refine Runs.bind (mulW_runsW C xin 35 P2W 28 (by decide) (by decide) st hwb
    (by rw [hP2, h28]; omega)) (fun a1 ⟨h1d, h1k, h1ia, h1da, h1dirty, h1stk, h1wb⟩ => ?_)
  rw [hP2, h28] at h1d
  refine Runs.seq_op trivial (Runs.gen fun a2 ha2 => ?_)
  have ha2k : ∀ j : Wd, j ≠ 35 → a2.w j = a1.w j := by
    intro j hj; rw [ha2]; simp [Op.apply, hj]
  have ha235 : a2.w 35 = 2 ^ L * v.layer + v.index := by
    rw [ha2]; simp [Op.apply, h1d]
    rw [h1k 29 (by decide), h29]; exact Nat.mod_eq_of_lt (by omega)
  have ha2wb : WB (wOf C) a2 := by
    rw [ha2]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial h1wb
  have ha29 : a2.w 9 = 2 ^ L * (C.depth + 1) := by
    rw [ha2k 9 (by decide), h1k 9 (by decide), h9]
  have ha22 : a2.w 2 = C.depth := by rw [ha2k 2 (by decide), h1k 2 (by decide), h2]
  refine Runs.bind (mulW_runsW C xin 19 9 2 (by decide) (by decide) a2 ha2wb
    (by rw [ha29, ha22]; omega)) (fun a3 ⟨h3d, h3k, h3ia, h3da, h3dirty, h3stk, h3wb⟩ => ?_)
  rw [ha29, ha22] at h3d
  refine Runs.seq_op trivial (Runs.gen fun a4 ha4 => ?_)
  have ha4k : ∀ j : Wd, j ≠ 35 → a4.w j = a3.w j := by
    intro j hj; rw [ha4]; simp [Op.apply, hj]
  have ha435 : a4.w 35 = 2 ^ L * v.layer + v.index + 2 ^ L * (C.depth + 1) * C.depth := by
    rw [ha4]; simp [Op.apply, h3d]
    rw [h3k 35 (by decide), ha235]; exact Nat.mod_eq_of_lt (by omega)
  have ha4wb : WB (wOf C) a4 := by
    rw [ha4]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial h3wb
  have ha47 : a4.w KW = L := by
    show a4.w 7 = L
    rw [ha4k 7 (by decide), h3k 7 (by decide), ha2k 7 (by decide), h1k 7 (by decide), h7]
  refine Runs.bind (mulW_runsW C xin 19 KW 35 (by decide) (by decide) a4 ha4wb
    (by rw [ha47, ha435]; omega)) (fun a5 ⟨h5d, h5k, h5ia, h5da, h5dirty, h5stk, h5wb⟩ => ?_)
  rw [ha47, ha435] at h5d
  refine Runs.op trivial ?_
  have h510 : a5.w 10 = 2 ^ L := by
    rw [h5k 10 (by decide), ha4k 10 (by decide), h3k 10 (by decide), ha2k 10 (by decide),
      h1k 10 (by decide), h10]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Op.apply, h510, h5d]; exact Nat.mod_eq_of_lt hlt
  · intro j hj
    have n19 : j ≠ 19 := fun h => hj (Or.inl h)
    have n30 : j ≠ 30 := fun h => hj (Or.inr (Or.inl h))
    have n35 : j ≠ 35 := fun h => hj (Or.inr (Or.inr (Or.inl h)))
    have nS : ¬ IsScr j := fun h => hj (Or.inr (Or.inr (Or.inr h)))
    simp only [Op.apply, St.set_w, n30, if_false]
    rw [h5k j (fun h => h.elim n19 nS), ha4k j n35, h3k j (fun h => h.elim n19 nS), ha2k j n35,
      h1k j (fun h => h.elim n35 nS)]
  · show a5.ia = st.ia
    rw [h5ia, ha4, show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s (.add 35 35 19)).ia = s.ia
      from fun _ => rfl, h3ia, ha2, show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s
      (.add 35 35 29)).ia = s.ia from fun _ => rfl, h1ia]
  · show a5.da = st.da
    rw [h5da, ha4, show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s (.add 35 35 19)).da = s.da
      from fun _ => rfl, h3da, ha2, show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s
      (.add 35 35 29)).da = s.da from fun _ => rfl, h1da]
  · show a5.dirty = st.dirty
    rw [h5dirty, ha4, show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s
      (.add 35 35 19)).dirty = s.dirty from fun _ => rfl, h3dirty, ha2,
      show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s (.add 35 35 29)).dirty = s.dirty
      from fun _ => rfl, h1dirty]
  · show a5.stk = st.stk
    rw [h5stk, ha4, show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s
      (.add 35 35 19)).stk = s.stk from fun _ => rfl, h3stk, ha2,
      show ∀ s : St, (Op.apply (C.encode xin) (wOf C) s (.add 35 35 29)).stk = s.stk
      from fun _ => rfl, h1stk]
  · exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial h5wb
end F7
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
def outBitsF (C : SymCircuit) (D : List Bool) : List Bool :=
  C.outputs.map (fun o => decide (regVal D (rAddr C.fieldWidth C.depth o C.depth) C.fieldWidth % 2 = 1))
def obody (C : SymCircuit) (S : ℕ) : ℕ :=
  10 * (C.fieldWidth + 2) * stepC (wOf C) S + (10 * (C.fieldWidth + 2) * stepC (wOf C) S +
    ((10 * (wOf C + 2) * stepC (wOf C) S + (opCost (wOf C) S +
      (10 * (wOf C + 2) * stepC (wOf C) S + (opCost (wOf C) S +
      (10 * (wOf C + 2) * stepC (wOf C) S + opCost (wOf C) S))))) +
    (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
    (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S + opCost (wOf C) S)))))))))
def outCost (C : SymCircuit) (S : ℕ) : ℕ :=
  opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
    (C.outputs.length * (obody C S + ctlCost) + ctlCost)))
theorem Runs.op_gen {x : List Bool} {W S : ℕ} {o : Op} {st : St} {R : St → Prop}
    (hv : o.Valid S st) (h : ∀ s, s = o.apply x W st → R s) : Runs x W S (.op o) st R (opCost W S) :=
  Runs.op hv (h _ rfl)
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
theorem outPass_runs (hC : C.WellFormed) (hx : xin.length = C.numInputs) (st : St)
    (hctx : Ctx C xin (wOf C) st) (hwb : WB (wOf C) st) :
    Runs (C.encode xin) (wOf C) S outPass st
      (fun s => s.dirty = xorPrefix (outBitsF C st.dirty) st.dirty ∧
        KeepW (fun j => 19 ≤ j.val) st s ∧ s.stk = st.stk ∧ WB (wOf C) s)
      (outCost C S) := by
  have hW := wOf_ge C
  have hW4 : 4 ≤ wOf C := by omega
  have hLpos := fw_pos C
  have hLW : C.fieldWidth < wOf C := by unfold wOf; omega
  have h2W : 2 ≤ 2 ^ wOf C := le_trans (by norm_num)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ wOf C by omega))
  set D0 := st.dirty with hD0
  set B := outBitsF C D0 with hB
  set nO := C.outputs.length with hnO
  have hBlen : B.length = nO := by rw [hB]; unfold outBitsF; simp; rfl
  have hD0len : D0.length = capacity C.wireCount C.depth := hctx.dlen
  have hposlt : ∀ p, p ≤ outPos C + 2 * C.fieldWidth * nO → p < 2 ^ wOf C :=
    fun p hp => pos_lt C hC p hp
  have hnOlt : nO < 2 ^ wOf C := by
    have := nOut_le_w C; have := fw_bound C
    have : 2 ^ C.fieldWidth ≤ 2 ^ wOf C := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hst3 : st.w 3 = nO := hctx.w3
  have hst5 : st.w 5 = outPos C := hctx.w5
  have hst0 : st.w LW = C.fieldWidth := hctx.w0
  simp only [outPass, seqs]
  refine Runs.mono (c := opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
    ((nO - 0) * (obody C S + ctlCost) + ctlCost)))) ?_ (fun _ h => h)
    (by unfold outCost; rw [Nat.sub_zero])
  refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun s0 hs0 => ?_)))
  have hs031 : s0.w 31 = 0 := by rw [hs0]; simp [Op.apply]
  refine Runs.mono (Runs.loop (x := C.encode xin) (W := wOf C) (S := S)
    (R := fun s => s.dirty = xorPrefix B D0 ∧ KeepW (fun j => 19 ≤ j.val) st s ∧
      s.stk = st.stk ∧ WB (wOf C) s)
    (fun s => ∃ k, k ≤ nO ∧ s.w 31 = k ∧ s.w 34 = (if k < nO then 1 else 0) ∧
      s.ia = outPos C + 2 * C.fieldWidth * k ∧ s.dirty = xorPrefix (B.take k) D0 ∧
      KeepW (fun j => 19 ≤ j.val) st s ∧ s.stk = st.stk ∧ WB (wOf C) s)
    (fun s => nO - s.w 31) (fun s => (nO - s.w 31) * (obody C S + ctlCost) + ctlCost) ?_ ?_ s0 ?_)
    (fun _ h => h) (le_of_eq (by rw [hs031]))
  · rintro s ⟨k, hk, h31, h34, hia, hdi, hkw, hstk, hwbs⟩ h0
    have : ¬ k < nO := by intro h; rw [if_pos h] at h34; omega
    have hkn : k = nO := by omega
    subst hkn
    refine ⟨⟨?_, hkw, hstk, hwbs⟩, Nat.le_add_left _ _⟩
    rw [hdi, ← hBlen, List.take_length]
  · rintro s ⟨k, hk, h31, h34, hia, hdi, hkw, hstk, hwbs⟩ h1
    have hkn : k < nO := by by_contra h; rw [if_neg h] at h34; omega
    have hkn' : k < C.outputs.length := hkn
    have hkk : 2 * C.fieldWidth * k + 2 * C.fieldWidth ≤ 2 * C.fieldWidth * nO := by
      have := Nat.mul_le_mul_left (2 * C.fieldWidth) (show k + 1 ≤ nO by omega)
      rw [Nat.mul_succ] at this; exact this
    have hLs : s.w LW = C.fieldWidth := by rw [hkw LW (by decide), hst0]
    have hok := hC.output_valid _ (List.getElem_mem hkn')
    have hInL : InLayout C (.out C.outputs[k] C.depth) := ⟨le_rfl, hok⟩
    have henc := enc_out C xin hC hx k hkn'
    rw [List.getD_eq_getElem _ _ hkn'] at henc
    have hge := regAddr_ge C hC _ hInL
    have hrb := regAddr_bound C hC _ hInL
    simp only [regAddr] at hge hrb
    have hcost : ∀ f : St, f.w 31 = k + 1 → obody C S + ((nO - f.w 31) * (obody C S + ctlCost) +
        ctlCost) + ctlCost ≤ (nO - s.w 31) * (obody C S + ctlCost) + ctlCost := by
      intro f hf
      rw [hf, h31, show nO - k = (nO - (k + 1)) + 1 by omega, add_mul, one_mul]; omega
    refine ⟨obody C S, ?_⟩
    unfold obody
    refine Runs.bind (readField_runsW C xin 28 (by decide) (by decide) s hwbs C.fieldWidth hLs hLW
      (by rw [hia]; exact hposlt _ (by omega)))
      (fun b1 ⟨h1d, h1k, h1ia, h1da, h1dirty, h1stk, h1wb⟩ => ?_)
    rw [hia, henc.1] at h1d
    have hb1L : b1.w LW = C.fieldWidth := by rw [h1k LW (by decide), hLs]
    refine Runs.bind (readField_runsW C xin 29 (by decide) (by decide) b1 h1wb C.fieldWidth hb1L hLW
      (by rw [h1ia, hia]; exact hposlt _ (by omega)))
      (fun b2 ⟨h2d, h2k, h2ia, h2da, h2dirty, h2stk, h2wb⟩ => ?_)
    rw [h1ia, hia, henc.2] at h2d
    have hk2 : KeepW (fun j => 19 ≤ j.val) st b2 := by
      intro j hj
      rw [h2k j (fun h => h.elim (fun e => by subst e; exact hj (by decide))
        (fun e => by unfold IsScr at e; omega)),
        h1k j (fun h => h.elim (fun e => by subst e; exact hj (by decide))
        (fun e => by unfold IsScr at e; omega)), hkw j hj]
    have hctx2 : Ctx C xin (wOf C) b2 := ctx_of_keep C xin hctx hk2
      ⟨h2wb.1, h2wb.2.1, h2wb.2.2.1⟩ (by rw [h2dirty, h1dirty, hdi, xorPrefix_length])
    refine Runs.bind (raddrP_runs C xin hC b2 hctx2 h2wb _ hInL
      (by rw [h2k 28 (by decide), h1d]) h2d)
      (fun c ⟨hcd, hck, hcia, hcda, hcdirty, hcstk, hcwb⟩ => ?_)
    have hc31 : c.w 31 = k := by
      rw [hck 31 (by decide), h2k 31 (by decide), h1k 31 (by decide), h31]
    have hc3 : c.w 3 = nO := by
      rw [hck 3 (by decide), h2k 3 (by decide), h1k 3 (by decide), hkw 3 (by decide), hst3]
    have hcdi : c.dirty = xorPrefix (B.take k) D0 := by rw [hcdirty, h2dirty, h1dirty, hdi]
    have hcia' : c.ia = outPos C + 2 * C.fieldWidth * (k + 1) := by
      rw [hcia, h2ia, h1ia, hia]; ring
    have hck' : ∀ j : Wd, j.val < 19 → c.w j = st.w j := by
      intro j hj
      rw [hck j (by
        rintro (e | e | e | e)
        · subst e; exact absurd hj (by decide)
        · subst e; exact absurd hj (by decide)
        · subst e; exact absurd hj (by decide)
        · unfold IsScr at e; omega)]
      exact hk2 j (by omega)
    have hk1 : (k + 1) % 2 ^ wOf C = k + 1 := Nat.mod_eq_of_lt (by omega)
    set ra := rAddr C.fieldWidth C.depth C.outputs[k] C.depth with hra
    refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun g1 hg1 => ?_))
    have hg1k : ∀ j : Wd, j ≠ 32 → g1.w j = c.w j := by
      intro j hj; rw [hg1]; simp [Op.apply, hj]
    have hg132 : g1.w 32 = if c.dirty.getD ra false then 1 else 0 := by
      rw [hg1]; simp [Op.apply, hcd]
    have hg1di : g1.dirty = c.dirty := by rw [hg1]; rfl
    have hg1ia : g1.ia = c.ia := by rw [hg1]; rfl
    have hg1stk : g1.stk = c.stk := by rw [hg1]; rfl
    have hg1wb : WB (wOf C) g1 := by
      rw [hg1]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
        (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hcwb)
    refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun g2 hg2 => ?_))
    have hg2k : ∀ j : Wd, j ≠ 33 → g2.w j = g1.w j := by
      intro j hj; rw [hg2]; simp [Op.apply, hj]
    have hg233 : g2.w 33 = if c.dirty.getD k false then 1 else 0 := by
      rw [hg2]; simp [Op.apply, hg1k 31 (by decide), hc31, hg1di]
    have hg2da : g2.da = k := by rw [hg2]; simp [Op.apply, hg1k 31 (by decide), hc31]
    have hg2di : g2.dirty = c.dirty := by rw [hg2]; simp [Op.apply, hg1di]
    have hg2ia : g2.ia = c.ia := by rw [hg2]; simp [Op.apply, hg1ia]
    have hg2stk : g2.stk = c.stk := by rw [hg2]; simp [Op.apply, hg1stk]
    have hg2wb : WB (wOf C) g2 := by
      rw [hg2]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
        (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hg1wb)
    refine Runs.seq_op trivial (Runs.seq_op trivial (Runs.gen fun g3 hg3 => ?_))
    have hg3k : ∀ j : Wd, j ≠ 33 → g3.w j = g2.w j := by
      intro j hj; rw [hg3]; simp [Op.apply, hj]
    have hg3di : g3.dirty = c.dirty.set k (xor (c.dirty.getD k false) (c.dirty.getD ra false)) := by
      rw [hg3, ← xor_bits]; simp only [Op.apply, St.set_w, St.set_dirty, St.set_da, if_true]
      rw [hg2da, hg2di, hg233, hg2k 32 (by decide), hg132]
    have hg3ia : g3.ia = c.ia := by rw [hg3]; simp [Op.apply, hg2ia]
    have hg3stk : g3.stk = c.stk := by rw [hg3]; simp [Op.apply, hg2stk]
    have hg3wb : WB (wOf C) g3 := by
      rw [hg3]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
        (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hg2wb)
    have hg331 : g3.w 31 = k := by
      rw [hg3k 31 (by decide), hg2k 31 (by decide), hg1k 31 (by decide), hc31]
    have hg33 : g3.w 3 = nO := by
      rw [hg3k 3 (by decide), hg2k 3 (by decide), hg1k 3 (by decide), hc3]
    refine Runs.seq_op trivial (Runs.op_gen trivial fun f hf => ?_)
    have hf31 : f.w 31 = k + 1 := by rw [hf]; simp [Op.apply, hg331, hk1]
    have hbit : B.getD k false = D0.getD ra false := by
      rw [hB]; unfold outBitsF
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map]
      rw [lsb_eq _ _ _ hLpos]
    refine ⟨⟨k + 1, by omega, hf31, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hcost f hf31⟩
    · rw [hf]; simp [Op.apply, hg331, hk1, hg33]
    · rw [hf]; simp only [Op.apply, St.set_ia]; rw [hg3ia, hcia']
    · rw [hf]; simp only [Op.apply, St.set_dirty]
      rw [hg3di, hcdi, xorPrefix_getD_ge _ _ _ (by simp),
        xorPrefix_getD_ge _ _ _ (by simp; omega), xorPrefix_take_succ B D0 k (by omega) (by omega),
        hbit]
    · intro j hj
      have hj' : j.val < 19 := by omega
      have n31 : j ≠ 31 := fun e => by subst e; exact absurd hj' (by decide)
      have n32 : j ≠ 32 := fun e => by subst e; exact absurd hj' (by decide)
      have n33 : j ≠ 33 := fun e => by subst e; exact absurd hj' (by decide)
      have n34 : j ≠ 34 := fun e => by subst e; exact absurd hj' (by decide)
      rw [hf]; simp only [Op.apply, St.set_w, n31, n34, if_false]
      rw [hg3k j n33, hg2k j n33, hg1k j n32]
      exact hck' j hj'
    · rw [hf]; simp only [Op.apply, St.set_stk]; rw [hg3stk, hcstk, h2stk, h1stk, hstk]
    · rw [hf]
      exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
        (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hg3wb)
    · rw [hf31, h31]; omega
  · refine ⟨0, Nat.zero_le _, hs031, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs0]; simp [Op.apply, hst3]
    · rw [hs0]; simp [Op.apply, hst5]
    · rw [hs0]; simp [Op.apply, xorPrefix]; rfl
    · intro j hj
      have n31 : j ≠ 31 := fun e => by subst e; exact hj (by decide)
      have n34 : j ≠ 34 := fun e => by subst e; exact hj (by decide)
      rw [hs0]; simp [Op.apply, n31, n34]
    · rw [hs0]; rfl
    · rw [hs0]; exact op_wb (x := C.encode xin) (S := S) hW4 _ trivial
        (op_wb (x := C.encode xin) (S := S) hW4 _ trivial
        (op_wb (x := C.encode xin) (S := S) hW4 _ trivial hwb))
def noStk : Prog → Bool
  | .op (.push _) => false
  | .op (.pop _) => false
  | .op _ => true
  | .seq p q => noStk p && noStk q
  | .ite _ p q => noStk p && noStk q
  | .loop _ p => noStk p
theorem apply_stk {x : List Bool} {W : ℕ} (o : Op) (ho : noStk (.op o) = true) (st : St)
    (σ : List ℕ) : o.apply x W { st with stk := σ } = { o.apply x W st with stk := σ } := by
  cases o <;> simp [noStk] at ho <;> rfl
theorem run_stk {x : List Bool} {W S : ℕ} {P : Prog} {st st₂ : St} {c : ℕ}
    (h : Run x W S P st st₂ c) (σ : List ℕ) :
    noStk P = true → Run x W S P { st with stk := σ } { st₂ with stk := σ } c := by
  induction h with
  | @op o st hv =>
    intro hP
    rw [← apply_stk o hP]
    refine Run.op ?_
    cases o <;> simp [noStk] at hP <;> trivial
  | seq _ _ ih1 ih2 =>
    intro hP; simp only [noStk, Bool.and_eq_true] at hP
    exact Run.seq (ih1 hP.1) (ih2 hP.2)
  | iteT hk _ ih =>
    intro hP; simp only [noStk, Bool.and_eq_true] at hP
    exact Run.iteT hk (ih hP.1)
  | iteF hk _ ih =>
    intro hP; simp only [noStk, Bool.and_eq_true] at hP
    exact Run.iteF hk (ih hP.2)
  | loopF hk => intro _; exact Run.loopF hk
  | loopT hk _ _ ih1 ih2 =>
    intro hP
    exact Run.loopT hk (ih1 hP) (ih2 hP)
theorem outPass_noStk : noStk outPass = true := by decide
theorem outCost_aux (L W A n o ct : ℕ) (hW : W = 8 * L) (hA : 1 ≤ A) (hn : n ≤ A) :
    o + (o + (o + (n * (10 * (L + 2) * (o + ct) + (10 * (L + 2) * (o + ct) +
      ((10 * (W + 2) * (o + ct) + (o + (10 * (W + 2) * (o + ct) + (o +
      (10 * (W + 2) * (o + ct) + o))))) +
      (o + (o + (o + (o + (o + (o + (o + o))))))))) + ct) + ct))) ≤
      2000 * (W + 2) * A * (o + ct) := by
  have h1 : 10 * (L + 2) * (o + ct) + (10 * (L + 2) * (o + ct) +
      ((10 * (W + 2) * (o + ct) + (o + (10 * (W + 2) * (o + ct) + (o +
      (10 * (W + 2) * (o + ct) + o))))) +
      (o + (o + (o + (o + (o + (o + (o + o))))))))) + ct ≤ 100 * (W + 2) * (o + ct) := by
    subst hW
    nlinarith [Nat.zero_le (L * o), Nat.zero_le (L * ct)]
  have h2 := Nat.mul_le_mul hn h1
  have h3 : A * (100 * (W + 2) * (o + ct)) + 4 * (o + ct) ≤ 2000 * (W + 2) * A * (o + ct) := by
    have : 4 * (o + ct) ≤ 4 * (W + 2) * A * (o + ct) := by
      apply Nat.mul_le_mul_right
      nlinarith
    nlinarith [Nat.zero_le (A * (W + 2) * (o + ct))]
  nlinarith
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
theorem outCost_le (hC : C.WellFormed) : outCost C S ≤ stepBound C (wOf C) S := by
  have := outCost_aux C.fieldWidth (wOf C) (C.wireCount + C.depth + 1) C.outputs.length
    (opCost (wOf C) S) ctlCost rfl (by omega) (by have := nOut_le_w C; omega)
  unfold outCost obody stepBound
  unfold stepC
  exact this
theorem outPass_specF :
    Spec (C.encode xin) (wOf C) S outPass (fun st => Ctx C xin (wOf C) st)
      (fun st st' => st'.dirty = xorPrefix (outBitsF C st.dirty) st.dirty ∧
        Ctx C xin (wOf C) st' ∧ KeepW (fun i => 19 ≤ i.val) st st' ∧ st'.stk = st.stk)
      (fun _ => stepBound C (wOf C) S) := by
  intro st hctx
  have hctx0 : Ctx C xin (wOf C) { st with stk := [] } :=
    ⟨hctx.wf, hctx.xlen, hctx.W_eq, hctx.bound, hctx.ia_lt, hctx.da_lt, hctx.dlen, hctx.w0,
      hctx.w1, hctx.w2, hctx.w3, hctx.w4, hctx.w5, hctx.w7, hctx.w8, hctx.w9, hctx.w10, hctx.w11,
      hctx.w12⟩
  have hwb0 : WB (wOf C) { st with stk := [] } :=
    ⟨hctx.bound, hctx.ia_lt, hctx.da_lt, by simp⟩
  obtain ⟨s, c, hr, ⟨hdi, hk, hstk, hwb⟩, hc⟩ :=
    outPass_runs C xin (S := S) hctx.wf hctx.xlen _ hctx0 hwb0
  have hr' := run_stk hr st.stk outPass_noStk
  have e : { ({ st with stk := [] } : St) with stk := st.stk } = st := by cases st; rfl
  rw [e] at hr'
  refine ⟨_, c, hr', ⟨hdi, ?_, hk, rfl⟩, hc.trans (outCost_le C hctx.wf)⟩
  exact ctx_of_keep C xin hctx0 hk ⟨hwb.1, hwb.2.1, hwb.2.2.1⟩
    (by show s.dirty.length = st.dirty.length; rw [hdi, xorPrefix_length])
    |> fun h => ⟨h.wf, h.xlen, h.W_eq, h.bound, h.ia_lt, h.da_lt, h.dlen, h.w0, h.w1, h.w2, h.w3,
      h.w4, h.w5, h.w7, h.w8, h.w9, h.w10, h.w11, h.w12⟩
end F7
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494
namespace F7
open CatalyticSorting494.Sorting
theorem list_ext_getD {l l' : List Bool} (h : l.length = l'.length)
    (hp : ∀ p, p < l.length → l.getD p false = l'.getD p false) : l = l' := by
  apply List.ext_getElem h
  intro p h1 h2
  have := hp p h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
theorem xorPrefix_getD_lt : ∀ (l D : List Bool) (p : ℕ), p < l.length → p < D.length →
    (xorPrefix l D).getD p false = xor (D.getD p false) (l.getD p false)
  | [], _, p, h, _ => by simp at h
  | _ :: _, [], p, _, h => by simp at h
  | o :: os, t :: D, 0, _, _ => by simp [xorPrefix]
  | o :: os, t :: D, p + 1, h1, h2 => by
    simp only [xorPrefix, List.getD_cons_succ]
    exact xorPrefix_getD_lt os D p (by simp at h1; omega) (by simp at h2; omega)
theorem regVal_congr {D D' : List Bool} {a K : ℕ}
    (h : ∀ t, t < K → D.getD (a + t) false = D'.getD (a + t) false) :
    regVal D a K = regVal D' a K := by
  unfold regVal
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [h t (List.mem_range.mp ht)]
theorem lsb_add (r : ℕ) (e : Bool) :
    decide ((r + (if e then 1 else 0)) % 2 = 1) = xor (decide (r % 2 = 1)) e := by
  cases e
  · simp
  · rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [Nat.add_mod, h]
variable (C : SymCircuit) (xin : List Bool) {S : ℕ}
theorem ctx_set {W : ℕ} {st : St} (h : Ctx C xin W st) (d : Wd) (hd : 13 ≤ d.val) {v : ℕ}
    (hv : v < 2 ^ W) : Ctx C xin W (st.set d v) := by
  have e : ∀ j : Wd, j.val < 13 → (st.set d v).w j = st.w j := by
    intro j hj
    have : j ≠ d := fun h' => by subst h'; omega
    simp [this]
  obtain ⟨wf, xlen, W_eq, bound, ia_lt, da_lt, dlen, w0, w1, w2, w3, w4, w5, w7, w8, w9, w10,
    w11, w12⟩ := h
  refine ⟨wf, xlen, W_eq, fun i => ?_, ia_lt, da_lt, dlen,
    (e 0 (by decide)).trans w0, (e 1 (by decide)).trans w1, (e 2 (by decide)).trans w2,
    (e 3 (by decide)).trans w3, (e 4 (by decide)).trans w4, (e 5 (by decide)).trans w5,
    (e 7 (by decide)).trans w7, (e 8 (by decide)).trans w8, (e 9 (by decide)).trans w9,
    (e 10 (by decide)).trans w10, (e 11 (by decide)).trans w11, (e 12 (by decide)).trans w12⟩
  simp only [St.set_w]
  split_ifs
  · exact hv
  · exact bound i
theorem mods_divide : ModsDivide C (2 ^ C.fieldWidth) := by
  intro lam g hg
  have hLpos := fw_pos C
  have hf : g.inputs.length < 2 ^ C.fieldWidth := by
    rcases getD_mem_or C.layers lam [] with h' | h'
    · have h1 := layer_sum_le_w C _ h'
      have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun g : SymGate =>
        g.inputs.length + 1) hg)
      have := fw_lt C
      omega
    · rw [h'] at hg; simp at hg
  unfold modOf
  apply pow_dvd_pow
  rcases Nat.eq_zero_or_pos g.inputs.length with h0 | hpos
  · rw [h0]; simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hf
    omega
theorem bit_of_decode {D D' : List Bool} (r : RName) (hr : InLayout C r)
    (h : decode C D r = decode C D' r) (p : ℕ) (hp1 : regAddr C r ≤ p)
    (hp2 : p < regAddr C r + C.fieldWidth) : D.getD p false = D'.getD p false := by
  have hv : regVal D (regAddr C r) C.fieldWidth = regVal D' (regAddr C r) C.fieldWidth := by
    have := congrArg ZMod.val h
    simp only [decode, if_pos hr, ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (regVal_lt _ _ _), Nat.mod_eq_of_lt (regVal_lt _ _ _)] at this
  have h1 := regVal_testBit D (regAddr C r) C.fieldWidth (p - regAddr C r)
  have h2 := regVal_testBit D' (regAddr C r) C.fieldWidth (p - regAddr C r)
  rw [hv, h2, show regAddr C r + (p - regAddr C r) = p by omega] at h1
  simpa [show p - regAddr C r < C.fieldWidth by omega] using h1.symm
theorem decode_xorPrefix (hC : C.WellFormed) (l D : List Bool) (hl : l.length ≤ C.outputs.length) :
    decode C (xorPrefix l D) = decode C D := by
  funext r
  unfold decode
  split_ifs with hr
  · have hge := regAddr_ge C hC r hr
    rw [regVal_congr (fun t _ => xorPrefix_getD_ge l D _ (by omega))]
  · rfl
theorem main_cost_le (SB X P o c1 c2 c4 c5 c6 : ℕ) (hSB : SB ≤ X) (ho : o ≤ X) (hP : 4 ≤ P)
    (h1 : c1 ≤ SB) (h2 : c2 ≤ SB) (h4 : c4 ≤ P * X) (h5 : c5 ≤ SB) (h6 : c6 ≤ P * X) :
    c1 + (c2 + (o + (c4 + (c5 + c6)))) ≤ 4 * P * X := by
  have := Nat.mul_le_mul_right X hP
  nlinarith
theorem mainProg_main (hC : C.WellFormed) (hx : xin.length = C.numInputs) (z : List Bool)
    (hz : z.length = capacity C.wireCount C.depth) (hS : C.depth + 1 ≤ S) :
    ∃ st' c, Run (C.encode xin) (wOf C) S mainProg (St.init C.fieldWidth z) st' c ∧
      st'.dirty = xorPrefix (C.eval xin) z ∧
      c ≤ 2 ^ (C.depth + 4) * (stepBound C (wOf C) S + 100 * stepC (wOf C) S) := by
  obtain ⟨s1, c1, r1, ⟨hctx1, hdi1, hstk1⟩, hc1⟩ := setupCtx_runs C xin (S := S) hC hx z hz
  obtain ⟨s2, c2, r2, ⟨hdi2, hctx2, hk2, hstk2⟩, hc2⟩ := outPass_specF C xin (S := S) s1 hctx1
  have r3 : Run (C.encode xin) (wOf C) S (.op (.copy 16 2)) s2 (s2.set 16 (s2.w 2))
      (opCost (wOf C) S) := Run.op trivial
  have hs316 : (s2.set 16 (s2.w 2)).w 16 = C.depth := by simp [hctx2.w2]
  have hctx3 : Ctx C xin (wOf C) (s2.set 16 (s2.w 2)) :=
    ctx_set C xin hctx2 16 (by decide) (hctx2.bound 2)
  obtain ⟨s4, c4, r4, ⟨hdec4, hrf4, hctx4, hstk4, h164⟩, hc4⟩ :=
    runA_spec C xin S false hS _ ⟨hctx3, by rw [hs316], by simp [hstk2, hstk1]⟩
  obtain ⟨s5, c5, r5, ⟨hdi5, hctx5, hk5, hstk5⟩, hc5⟩ := outPass_specF C xin (S := S) s4 hctx4
  have h516 : s5.w 16 = C.depth := by rw [hk5 16 (by decide), h164, hs316]
  obtain ⟨s6, c6, r6, ⟨hdec6, hrf6, -, -, -⟩, hc6⟩ :=
    runA_spec C xin S true hS s5 ⟨hctx5, by rw [h516], by rw [hstk5, hstk4]⟩
  refine ⟨s6, c1 + (c2 + (opCost (wOf C) S + (c4 + (c5 + c6)))), ?_, ?_, ?_⟩
  · simp only [mainProg, seqs]
    exact Run.seq r1 (Run.seq r2 (Run.seq r3 (Run.seq r4 (Run.seq r5 r6))))
  · 
    have hN : ModsDivide C (NC C) := mods_divide C
    haveI : NeZero (NC C) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hLpos := fw_pos C
    rw [hs316] at hdec4
    rw [h516] at hdec6
    simp only [Bool.not_false, Bool.not_true] at hdec4 hdec6
    have hd3 : (s2.set 16 (s2.w 2)).dirty = s2.dirty := rfl
    rw [hd3] at hdec4 hrf4
    rw [hdi1] at hdi2
    set B0 := outBitsF C z with hB0
    set nO := C.outputs.length with hnO
    have hB0len : B0.length = nO := by rw [hB0]; unfold outBitsF; simp; rfl
    have hB2len : (outBitsF C s4.dirty).length = nO := by unfold outBitsF; simp; rfl
    have hElen : (C.eval xin).length = nO := by unfold SymCircuit.eval; simp; rfl
    have F1 : decode C s2.dirty = decode C z := by
      rw [hdi2]; exact decode_xorPrefix C hC _ _ (by omega)
    have F2 : decode C s4.dirty = cookA C (NC C) xin C.depth true (decode C z) := by
      rw [hdec4, F1]
    have F3 : decode C s5.dirty = decode C s4.dirty := by
      rw [hdi5]; exact decode_xorPrefix C hC _ _ (by omega)
    have F4 : decode C s6.dirty = decode C z := by
      rw [hdec6, F3, F2]; exact cookA_inv C (NC C) xin hC hx hN C.depth le_rfl _
    have F5 : ∀ k, k < nO → (outBitsF C s4.dirty).getD k false =
        xor (B0.getD k false) ((C.eval xin).getD k false) := by
      intro k hk
      have hk' : k < C.outputs.length := hk
      have hok : NodeOK C (C.depth + 1) C.outputs[k] := hC.output_valid _ (List.getElem_mem hk')
      have hIn : InLayout C (.out C.outputs[k] C.depth) := ⟨le_rfl, hok⟩
      have hval : regVal s4.dirty (rAddr C.fieldWidth C.depth C.outputs[k] C.depth) C.fieldWidth =
          (regVal z (rAddr C.fieldWidth C.depth C.outputs[k] C.depth) C.fieldWidth +
            (if nodeVal C xin C.outputs[k] then 1 else 0)) % 2 ^ C.fieldWidth := by
        have h := congrFun F2 (.out C.outputs[k] C.depth)
        rw [cookA_out C (NC C) xin hC hx hN C.depth le_rfl (decode C z) _ hok] at h
        simp only [decode, if_pos hIn, regAddr] at h
        have hc : ((regVal z (rAddr C.fieldWidth C.depth C.outputs[k] C.depth) C.fieldWidth +
            (if nodeVal C xin C.outputs[k] then 1 else 0) : ℕ) : ZMod (2 ^ C.fieldWidth)) =
            (regVal z (rAddr C.fieldWidth C.depth C.outputs[k] C.depth) C.fieldWidth :
              ZMod (2 ^ C.fieldWidth)) + (if nodeVal C xin C.outputs[k] then 1 else 0) := by
          push_cast; split_ifs <;> simp
        rw [← hc] at h
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (regVal_lt _ _ _)] at this
        exact this
      rw [hB0]
      unfold outBitsF SymCircuit.eval
      rw [List.getD_eq_getElem _ _ (by simp; exact hk'), List.getD_eq_getElem _ _ (by simp; exact hk'),
        List.getD_eq_getElem _ _ (by simp; exact hk')]
      simp only [List.getElem_map]
      rw [hval, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
      exact lsb_add _ _
    have hlen : s6.dirty.length = z.length := by
      rw [hrf6.1, hdi5, xorPrefix_length, hrf4.1, hdi2, xorPrefix_length]
    apply list_ext_getD (by rw [hlen, xorPrefix_length])
    intro p hp
    rw [hlen] at hp
    by_cases hout : ∀ r, InLayout C r → ¬ (regAddr C r ≤ p ∧ p < regAddr C r + C.fieldWidth)
    · rw [hrf6.2 p hout, hdi5]
      have hl4 : s4.dirty.length = z.length := by rw [hrf4.1, hdi2, xorPrefix_length]
      rcases Nat.lt_or_ge p nO with hpn | hpn
      · rw [xorPrefix_getD_lt _ _ _ (by omega) (by omega), hrf4.2 p hout, hdi2,
          xorPrefix_getD_lt _ _ _ (by omega) (by omega), F5 p hpn,
          xorPrefix_getD_lt _ _ _ (by omega) (by omega)]
        cases z.getD p false <;> cases B0.getD p false <;> cases (C.eval xin).getD p false <;> rfl
      · rw [xorPrefix_getD_ge _ _ _ (by omega), hrf4.2 p hout, hdi2,
          xorPrefix_getD_ge _ _ _ (by omega), xorPrefix_getD_ge _ _ _ (by omega)]
    · push_neg at hout
      obtain ⟨r, hr, h1, h2⟩ := hout
      have hge := regAddr_ge C hC r hr
      rw [bit_of_decode C r hr (congrFun F4 r) p h1 h2, xorPrefix_getD_ge _ _ _ (by omega)]
  · 
    have hsu := setupCost_le C (S := S) hC
    have hX : stepBound C (wOf C) S ≤ stepBound C (wOf C) S + 100 * stepC (wOf C) S := by omega
    have ho : opCost (wOf C) S ≤ stepBound C (wOf C) S + 100 * stepC (wOf C) S := by
      unfold stepC; omega
    have hP : 4 ≤ 2 ^ (C.depth + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (C.depth + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : c4 ≤ 2 ^ (C.depth + 2) * (stepBound C (wOf C) S + 100 * stepC (wOf C) S) := by
      have := hc4; simp only [hs316] at this; exact this
    have h6 : c6 ≤ 2 ^ (C.depth + 2) * (stepBound C (wOf C) S + 100 * stepC (wOf C) S) := by
      have := hc6; simp only [h516] at this; exact this
    have := main_cost_le _ _ _ _ c1 c2 c4 c5 c6 hX ho hP (hc1.trans hsu) hc2 h4 hc5 h6
    rw [show 2 ^ (C.depth + 4) = 4 * 2 ^ (C.depth + 2) by rw [pow_add, pow_add]; ring, mul_assoc]
    rw [mul_assoc] at this
    exact this
end F7
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
theorem setupCtx_spec (hC : C.WellFormed) (hx : xin.length = C.numInputs) (z : List Bool)
    (hz : z.length = capacity C.wireCount C.depth) :
    Spec (C.encode xin) (wOf C) S setupCtx (fun st => st = St.init C.fieldWidth z)
      (fun _ st' => Ctx C xin (wOf C) st' ∧ st'.dirty = z ∧ st'.stk = [])
      (fun _ => stepBound C (wOf C) S) := by
  intro st hst
  subst hst
  obtain ⟨s, c, hr, hR, hc⟩ := F7.setupCtx_runs C xin (S := S) hC hx z hz
  exact ⟨s, c, hr, hR, hc.trans (F7.setupCost_le C hC)⟩
def outBits (C : SymCircuit) (D : List Bool) : List Bool :=
  C.outputs.map (fun o => decide (regVal D (rAddr C.fieldWidth C.depth o C.depth) C.fieldWidth % 2 = 1))
theorem outPass_spec :
    Spec (C.encode xin) (wOf C) S outPass (fun st => Ctx C xin (wOf C) st)
      (fun st st' => st'.dirty = xorPrefix (outBits C st.dirty) st.dirty ∧
        Ctx C xin (wOf C) st' ∧ KeepW (fun i => 19 ≤ i.val) st st' ∧ st'.stk = st.stk)
      (fun _ => stepBound C (wOf C) S) :=
  F7.outPass_specF C xin
def mainBound (C : SymCircuit) (S : ℕ) : ℕ :=
  2 ^ (C.depth + 4) * (stepBound C (wOf C) S + 100 * stepC (wOf C) S)
theorem mainProg_correct (hC : C.WellFormed) (hx : xin.length = C.numInputs) (z : List Bool)
    (hz : z.length = capacity C.wireCount C.depth) (hS : C.depth + 1 ≤ S) :
    ∃ st' c, Run (C.encode xin) (wOf C) S mainProg (St.init C.fieldWidth z) st' c ∧
      st'.dirty = xorPrefix (C.eval xin) z ∧ c ≤ mainBound C S := by
  unfold mainBound
  exact F7.mainProg_main C xin hC hx z hz hS
end CS494
end


