-- Prove2me | Definitions.hex_71.hex_18.Def_CS494_T11U3
-- name    : CS494_T11U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:08:26.959362+00:00
-- url     : https://prove2.me/theorems/7118c5ad-844b-42c4-8894-847a4fddb423
-- title:
--   Catalytic circuit evaluation library, unit 3 (recursion driver lemmas)
-- statement:
--   Library unit for the machine-level formalization of Theorem 1.1 (catalytic evaluation of symmetric circuits): structured machine code and its compiler to the catalytic machine model, a word machine (L1) with Hoare-style specifications and macros, the abstract Cook-trick recursion over registers, and the register/encoding layouts used by the evaluator. It contains definitions together with the lemmas about them that later units use.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1, proof of Theorem 1.1

import Definitions.hex_d2.hex_8c.Def_CS494_T11U1

section
set_option autoImplicit false
namespace CS494
def Reach (x : List Bool) (W S : ℕ) (P : Prog) (st : St) (Q : St → Prop) (B : ℕ) : Prop :=
  ∃ st' c, Run x W S P st st' c ∧ Q st' ∧ c ≤ B
namespace Reach
variable {x : List Bool} {W S : ℕ}
theorem mono {P : Prog} {st : St} {Q Q' : St → Prop} {B B' : ℕ} (h : Reach x W S P st Q B)
    (hQ : ∀ s, Q s → Q' s) (hB : B ≤ B') : Reach x W S P st Q' B' := by
  obtain ⟨s, c, hr, hq, hc⟩ := h
  exact ⟨s, c, hr, hQ s hq, hc.trans hB⟩
theorem seq {P P' : Prog} {st : St} {Q1 Q2 : St → Prop} {B1 B2 : ℕ} (h1 : Reach x W S P st Q1 B1)
    (h2 : ∀ s, Q1 s → Reach x W S P' s Q2 B2) : Reach x W S (.seq P P') st Q2 (B1 + B2) := by
  obtain ⟨s, c, hr, hq, hc⟩ := h1
  obtain ⟨s', c', hr', hq', hc'⟩ := h2 s hq
  exact ⟨s', c + c', Run.seq hr hr', hq', Nat.add_le_add hc hc'⟩
theorem op {o : Op} {st : St} {Q : St → Prop} (hv : o.Valid S st) (hq : Q (o.apply x W st)) :
    Reach x W S (.op o) st Q (opCost W S) :=
  ⟨_, _, Run.op hv, hq, le_rfl⟩
theorem opSeq {o : Op} {P : Prog} {st : St} {Q : St → Prop} {B : ℕ} (hv : o.Valid S st)
    (h : Reach x W S P (o.apply x W st) Q B) : Reach x W S (.seq (.op o) P) st Q (opCost W S + B) :=
  seq (op (Q := fun s => s = o.apply x W st) hv rfl) (fun s hs => hs ▸ h)
theorem iteT {k : Wd} {P P' : Prog} {st : St} {Q : St → Prop} {B : ℕ} (hk : st.w k % 2 = 1)
    (h : Reach x W S P st Q B) : Reach x W S (.ite k P P') st Q (B + ctlCost) := by
  obtain ⟨s, c, hr, hq, hc⟩ := h
  exact ⟨s, c + ctlCost, Run.iteT hk hr, hq, by omega⟩
theorem iteF {k : Wd} {P P' : Prog} {st : St} {Q : St → Prop} {B : ℕ} (hk : st.w k % 2 = 0)
    (h : Reach x W S P' st Q B) : Reach x W S (.ite k P P') st Q (B + ctlCost) := by
  obtain ⟨s, c, hr, hq, hc⟩ := h
  exact ⟨s, c + ctlCost, Run.iteF hk hr, hq, by omega⟩
theorem of_spec {P : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (h : Spec x W S P pre post cost) {st : St} (hp : pre st) {Q : St → Prop} {B : ℕ}
    (hQ : ∀ s, post st s → Q s) (hB : cost st ≤ B) : Reach x W S P st Q B := by
  obtain ⟨s, c, hr, hq, hc⟩ := h st hp
  exact ⟨s, c, hr, hQ s hq, hc.trans hB⟩
theorem loop {k : Wd} {P : Prog} {Inv : St → Prop} {Φ : St → ℕ}
    (hbody : ∀ st, Inv st → st.w k % 2 = 1 →
      ∃ st' c, Run x W S P st st' c ∧ Inv st' ∧ Φ st' + c + ctlCost ≤ Φ st) :
    ∀ st, Inv st → Reach x W S (.loop k P) st (fun s => Inv s ∧ s.w k % 2 = 0) (Φ st + ctlCost) := by
  intro st hst
  suffices H : ∀ n, ∀ st, Φ st ≤ n → Inv st →
      Reach x W S (.loop k P) st (fun s => Inv s ∧ s.w k % 2 = 0) (Φ st + ctlCost) from
    H _ st le_rfl hst
  intro n
  induction n with
  | zero =>
    intro st hΦ hi
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by omega⟩
    · obtain ⟨s1, c1, hr, hi1, hle⟩ := hbody st hi hb
      exfalso; unfold ctlCost at hle; omega
  | succ n ih =>
    intro st hΦ hi
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by omega⟩
    · obtain ⟨s1, c1, hr, hi1, hle⟩ := hbody st hi hb
      have hc : 0 < ctlCost := by unfold ctlCost; omega
      obtain ⟨s2, c2, hr2, hq2, hc2⟩ := ih s1 (by omega) hi1
      exact ⟨s2, c1 + c2 + ctlCost, Run.loopT hb hr hr2, hq2, by omega⟩
end Reach
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
variable (C : SymCircuit) (xin : List Bool)
def restF (ℓ f : ℕ) : Regs (NC C) → Regs (NC C) :=
  if f % 4 = 0 then cookA C (NC C) xin ℓ (decide (f < 4))
  else if f % 4 = 1 then
    (if f < 4 then fun ρ => stepV C (NC C) ℓ 1
        (cookA C (NC C) xin (ℓ - 1) false (stepIII C (NC C) ℓ 1 ρ))
     else fun ρ => stepI C (NC C) ℓ 1
        (cookA C (NC C) xin (ℓ - 1) false (stepIII C (NC C) ℓ (-1) ρ)))
  else (if f < 4 then stepV C (NC C) ℓ 1 else stepI C (NC C) ℓ 1)
def pend : ℕ → List ℕ → Regs (NC C) → Regs (NC C)
  | _, [], ρ => ρ
  | ℓ, f :: fs, ρ => restF C xin ℓ f (pend (ℓ - 1) fs ρ)
theorem pend_append (fs : List ℕ) (f : ℕ) (ℓ : ℕ) (ρ : Regs (NC C)) :
    pend C xin ℓ (fs ++ [f]) ρ = pend C xin ℓ fs (restF C xin (ℓ - fs.length) f ρ) := by
  induction fs generalizing ℓ with
  | nil => simp [pend]
  | cons g fs ih =>
    simp only [List.cons_append, pend, ih, List.length_cons]
    congr 3
    omega
def FrameOK (f : ℕ) : Prop := f % 4 < 3 ∧ f < 8
def newFrames (ℓ f : ℕ) : List ℕ :=
  if f % 4 = 0 then (if ℓ = 1 then [f + 1] else [f + 1, 0])
  else if f % 4 = 1 then (if ℓ = 1 then [f + 1] else [f + 1, 4])
  else []
def transF (ℓ f : ℕ) (ρ : Regs (NC C)) : Regs (NC C) :=
  if f % 4 = 0 then
    (let ρ1 := if f < 4 then stepI C (NC C) ℓ (-1) ρ else stepV C (NC C) ℓ (-1) ρ
     if ℓ = 1 then stepIn C (NC C) xin 1 ρ1 else ρ1)
  else if f % 4 = 1 then
    (let ρ1 := stepIII C (NC C) ℓ (if f < 4 then 1 else -1) ρ
     if ℓ = 1 then stepIn C (NC C) xin (-1) ρ1 else ρ1)
  else (if f < 4 then stepV C (NC C) ℓ 1 ρ else stepI C (NC C) ℓ 1 ρ)
theorem pend_append2 (fs : List ℕ) (f g : ℕ) (ℓ : ℕ) (ρ : Regs (NC C)) :
    pend C xin ℓ (fs ++ [f, g]) ρ =
      pend C xin ℓ fs (restF C xin (ℓ - fs.length) f (restF C xin (ℓ - fs.length - 1) g ρ)) := by
  rw [show fs ++ [f, g] = (fs ++ [f]) ++ [g] by simp, pend_append, pend_append]
  simp only [List.length_append, List.length_singleton]
  rw [show ℓ - (fs.length + 1) = ℓ - fs.length - 1 by omega]
theorem pend_step (ℓ0 : ℕ) (fs : List ℕ) (f ℓ : ℕ) (hf : FrameOK f) (hℓ : ℓ0 - fs.length = ℓ)
    (hl : 1 ≤ ℓ) (ρ : Regs (NC C)) :
    pend C xin ℓ0 (fs ++ newFrames ℓ f) (transF C xin ℓ f ρ) =
      pend C xin ℓ0 (fs ++ [f]) ρ := by
  rw [pend_append, hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨hf1, hf2⟩ := hf
  have hcases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [newFrames, transF, restF, pend_append, hℓ, cookA]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm1 : k + 1 + 1 ≠ 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [newFrames, transF, restF, pend_append2, hℓ, cookA]
def Fz (sb u : ℕ) : ℕ → ℕ
  | 0 => sb
  | m + 1 => 3 * u + 2 * Fz sb u m
def Gf (sb u ℓ f : ℕ) : ℕ :=
  if f % 4 = 0 then Fz sb u ℓ else if f % 4 = 1 then 2 * u + Fz sb u (ℓ - 1) else u
def work (sb u : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | ℓ, f :: fs => Gf sb u ℓ f + work sb u (ℓ - 1) fs
theorem work_append (sb u : ℕ) (fs : List ℕ) (f ℓ : ℕ) :
    work sb u ℓ (fs ++ [f]) = work sb u ℓ fs + Gf sb u (ℓ - fs.length) f := by
  induction fs generalizing ℓ with
  | nil => simp [work]
  | cons g fs ih =>
    simp only [List.cons_append, work, ih, List.length_cons]
    rw [show ℓ - 1 - fs.length = ℓ - (fs.length + 1) by omega]
    omega
def iterC (sb u ℓ f : ℕ) : ℕ := u + (if ℓ = 1 ∧ f % 4 < 2 then sb else 0)
theorem work_step (sb u ℓ0 : ℕ) (fs : List ℕ) (f ℓ : ℕ) (hf : FrameOK f)
    (hℓ : ℓ0 - fs.length = ℓ) (hl : 1 ≤ ℓ) :
    work sb u ℓ0 (fs ++ newFrames ℓ f) + iterC sb u ℓ f ≤ work sb u ℓ0 (fs ++ [f]) := by
  rw [work_append, hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨hf1, hf2⟩ := hf
  have hcases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by omega
  have h2 : ∀ a b, work sb u ℓ0 (fs ++ [a, b]) =
      work sb u ℓ0 fs + Gf sb u (ℓ0 - fs.length) a + Gf sb u (ℓ0 - fs.length - 1) b := by
    intro a b
    rw [show fs ++ [a, b] = (fs ++ [a]) ++ [b] by simp, work_append, work_append]
    simp only [List.length_append, List.length_singleton]
    rw [show ℓ0 - (fs.length + 1) = ℓ0 - fs.length - 1 by omega]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [newFrames, iterC, Gf, work_append, hℓ, Fz] <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm1 : k + 1 + 1 ≠ 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [newFrames, iterC, Gf, h2, hℓ, Fz] <;> omega
theorem Fz_le (sb u m : ℕ) : Fz sb u m + 3 * u ≤ 2 ^ m * (sb + 3 * u) := by
  induction m with
  | zero => simp [Fz]
  | succ m ih => simp only [Fz, pow_succ]; nlinarith
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
theorem wOf_ge (C : SymCircuit) : 8 ≤ wOf C := by
  unfold wOf SymCircuit.fieldWidth; omega
theorem pow_wOf_ge (C : SymCircuit) : 256 ≤ 2 ^ wOf C :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (wOf_ge C))
theorem set_w_ne (st : St) (d i : Wd) (v : ℕ) (h : i ≠ d) : (st.set d v).w i = st.w i :=
  Function.update_of_ne h _ _
theorem set_w_eq (st : St) (d : Wd) (v : ℕ) : (st.set d v).w d = v :=
  Function.update_self _ _ _
@[simp] theorem set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
@[simp] theorem set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem set_ia (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
theorem Ctx.of_words {C : SymCircuit} {xin : List Bool} {W : ℕ} {st st' : St}
    (h : Ctx C xin W st) (hw : ∀ i : Wd, i.val < 13 → st'.w i = st.w i)
    (hb : ∀ i, st'.w i < 2 ^ W) (hia : st'.ia = st.ia) (hda : st'.da = st.da)
    (hd : st'.dirty = st.dirty) : Ctx C xin W st' where
  wf := h.wf
  xlen := h.xlen
  W_eq := h.W_eq
  bound := hb
  ia_lt := hia ▸ h.ia_lt
  da_lt := hda ▸ h.da_lt
  dlen := hd ▸ h.dlen
  w0 := (hw 0 (by decide)).trans h.w0
  w1 := (hw 1 (by decide)).trans h.w1
  w2 := (hw 2 (by decide)).trans h.w2
  w3 := (hw 3 (by decide)).trans h.w3
  w4 := (hw 4 (by decide)).trans h.w4
  w5 := (hw 5 (by decide)).trans h.w5
  w7 := (hw 7 (by decide)).trans h.w7
  w8 := (hw 8 (by decide)).trans h.w8
  w9 := (hw 9 (by decide)).trans h.w9
  w10 := (hw 10 (by decide)).trans h.w10
  w11 := (hw 11 (by decide)).trans h.w11
  w12 := (hw 12 (by decide)).trans h.w12
theorem Ctx.set' {C : SymCircuit} {xin : List Bool} {W : ℕ} {st : St} (h : Ctx C xin W st)
    (d : Wd) (hd : 13 ≤ d.val) (v : ℕ) (hv : v < 2 ^ W) : Ctx C xin W (st.set d v) := by
  refine h.of_words (fun i hi => set_w_ne _ _ _ _ ?_) (fun i => ?_) rfl rfl rfl
  · intro e; subst e; omega
  · by_cases e : i = d
    · subst e; rw [set_w_eq]; exact hv
    · rw [set_w_ne _ _ _ _ e]; exact h.bound i
theorem Ctx.withStk {C : SymCircuit} {xin : List Bool} {W : ℕ} {st : St} (h : Ctx C xin W st)
    (l : List ℕ) : Ctx C xin W { st with stk := l } :=
  h.of_words (fun _ _ => rfl) h.bound rfl rfl rfl
theorem opCost_le_stepC (W S : ℕ) : opCost W S ≤ stepC W S := by unfold stepC; omega
theorem ctlCost_le_stepC (W S : ℕ) : ctlCost ≤ stepC W S := by unfold stepC; omega
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
section
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
def StepPostD (f : Regs (NC C) → Regs (NC C)) (st st' : St) : Prop :=
  decode C st'.dirty = f (decode C st.dirty) ∧ RegFrame C st.dirty st'.dirty ∧
    Ctx C xin (wOf C) st' ∧ KeepW (fun i => 19 ≤ i.val) st st' ∧ st'.stk = st.stk
def HStep : Prop := ∀ (k : Kind) (pos : Bool),
  Spec (C.encode xin) (wOf C) S (stepProg k pos)
    (fun st => Ctx C xin (wOf C) st ∧ 1 ≤ st.w 13 ∧ st.w 13 ≤ C.depth ∧ st.w 14 + 1 = st.w 13)
    (fun st st' => StepPostD C xin (stepFn C k pos (st.w 13)) st st')
    (fun _ => stepBound C (wOf C) S)
def HIn : Prop := ∀ (pos : Bool),
  Spec (C.encode xin) (wOf C) S (stepInProg pos)
    (fun st => Ctx C xin (wOf C) st)
    (fun st st' => StepPostD C xin (stepIn C (NC C) xin (sgnOf C pos)) st st')
    (fun _ => stepBound C (wOf C) S)
theorem keep19 {st st' : St} (h : KeepW (fun i => 19 ≤ i.val) st st') (i : Wd)
    (hi : i.val < 19) : st'.w i = st.w i := h i (by omega)
theorem callChild_reach (hin : HIn C xin S) (cb : Bool) (st : St)
    (hc : Ctx C xin (wOf C) st) (ℓ : ℕ) (h13 : st.w 13 = ℓ) (h1 : 1 ≤ ℓ)
    (h14 : st.w 14 = ℓ - 1) (hlen : st.stk.length + 1 ≤ S) (h15 : st.w 15 + 1 < 2 ^ wOf C) :
    Reach (C.encode xin) (wOf C) S (callChild cb) st (fun st' =>
      Ctx C xin (wOf C) st' ∧ st'.w 16 = st.w 16 ∧
      (ℓ = 1 → st'.stk = st.stk ∧
        decode C st'.dirty = stepIn C (NC C) xin (sgnOf C (!cb)) (decode C st.dirty) ∧
        RegFrame C st.dirty st'.dirty ∧ st'.w 13 = 1 ∧ st'.w 15 = st.w 15) ∧
      (ℓ ≠ 1 → st'.stk = st.stk ++ [frameC cb 0] ∧ st'.dirty = st.dirty ∧
        st'.w 13 = ℓ - 1 ∧ st'.w 15 = st.w 15 + 1))
      ((if ℓ = 1 then stepBound C (wOf C) S else 0) + 5 * stepC (wOf C) S) := by
  have hop := opCost_le_stepC (wOf C) S
  have hct := ctlCost_le_stepC (wOf C) S
  have hW := pow_wOf_ge C
  unfold callChild
  simp only [seqs]
  by_cases hℓ : ℓ = 1
  · subst hℓ
    refine Reach.mono (Reach.opSeq trivial (Reach.iteT ?_ (Reach.of_spec (hin (!cb)) ?_
      (fun s hs => ?_) le_rfl))) (fun s hs => hs) ?_
    · simp [Op.apply, set_w_eq, h14]
    · exact hc.set' 18 (by decide) _ (by split_ifs <;> omega)
    · obtain ⟨hd, hrf, hcs, hk, hstk⟩ := hs
      refine ⟨hcs, ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => absurd rfl h⟩
      · rw [keep19 hk 16 (by decide)]; rfl
      · rw [hstk]; rfl
      · rw [hd]; rfl
      · exact hrf
      · rw [keep19 hk 13 (by decide)]; exact h13
      · rw [keep19 hk 15 (by decide)]; rfl
    · simp; omega
  · refine Reach.mono (Reach.opSeq trivial (Reach.iteF ?_ (Reach.opSeq ?_ (Reach.opSeq trivial
      (Reach.op trivial ?_))))) (fun s hs => hs) ?_
    · have : ℓ - 1 ≠ 0 := by omega
      simp [Op.apply, set_w_eq, h14, this]
    · simp only [Op.Valid, Op.apply, set_stk]
      refine ⟨by unfold frameC; split_ifs <;> omega, by omega⟩
    · simp only [Op.apply]
      refine ⟨?_, ?_, fun h => absurd h hℓ, fun _ => ⟨?_, rfl, ?_, ?_⟩⟩
      · refine ((((hc.set' 18 (by decide) _ (by split_ifs <;> omega)).withStk _).set' 13
          (by decide) _ (hc.bound 14)).set' 15 (by decide) _ (Nat.mod_lt _ (by omega)))
      · simp [St.set]
      · simp [St.set]
      · simp [St.set, h14]
      · simp [St.set]
        exact Nat.mod_eq_of_lt h15
    · simp [hℓ]; omega
theorem depth_lt : C.depth + 2 < 2 ^ wOf C := by
  have h1 : C.depth + 2 < 2 ^ C.fieldWidth := by
    unfold SymCircuit.fieldWidth
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (C.wireCount + C.depth + 2)
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by unfold wOf; omega))
theorem frameC_mod (b : Bool) (p : ℕ) (hp : p < 4) : frameC b p % 4 = p := by
  cases b <;> simp [frameC] <;> omega
theorem frameC_lt4 (b : Bool) (p : ℕ) (hp : p < 4) : frameC b p < 4 ↔ b = false := by
  cases b <;> simp [frameC] <;> omega
theorem frameC_ok (b : Bool) (p : ℕ) (hp : p < 3) : FrameOK (frameC b p) := by
  cases b <;> simp [frameC, FrameOK] <;> omega
structure PhPre (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) : Prop where
  ctx : Ctx C xin (wOf C) st
  w16 : st.w 16 = ℓ0
  hd : ℓ0 ≤ C.depth
  hS : C.depth + 1 ≤ S
  stk : st.stk = fs
  w13 : st.w 13 = ℓ
  w14 : st.w 14 = ℓ - 1
  w15 : st.w 15 = fs.length + 1
  l1 : 1 ≤ ℓ
  lsum : ℓ + fs.length = ℓ0
def IterPost (ℓ0 : ℕ) (fs : List ℕ) (ℓ f : ℕ) (D : List Bool) (st' : St) : Prop :=
  Ctx C xin (wOf C) st' ∧ st'.w 16 = ℓ0 ∧ st'.stk = fs ++ newFrames ℓ f ∧
    st'.w 15 = (fs ++ newFrames ℓ f).length ∧ st'.w 13 + (fs ++ newFrames ℓ f).length = ℓ0 + 1 ∧
    decode C st'.dirty = transF C xin ℓ f (decode C D) ∧ RegFrame C D st'.dirty
theorem phase01_reach (hst : HStep C xin S) (hin : HIn C xin S) (b : Bool) (p : ℕ) (hp : p < 2)
    (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) (h : PhPre C xin S ℓ0 fs ℓ st) :
    Reach (C.encode xin) (wOf C) S (if p = 0 then phase0 b else phase1 b) st
      (IterPost C xin ℓ0 fs ℓ (frameC b p) st.dirty)
      (stepBound C (wOf C) S + (if ℓ = 1 then stepBound C (wOf C) S else 0) +
        6 * stepC (wOf C) S) := by
  have hop := opCost_le_stepC (wOf C) S
  have hdl := depth_lt C
  have hd := h.hd
  have hS := h.hS
  have hl1 := h.l1
  have hls := h.lsum
  let k : Kind := if p = 0 then (if b then .V else .I) else .III
  let pos : Bool := if p = 0 then false else !b
  let cb : Bool := if p = 0 then false else true
  have hprog : (if p = 0 then phase0 b else phase1 b) =
      .seq (stepProg k pos) (.seq (.op (.push (frameC b (p + 1)))) (callChild cb)) := by
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl
  rw [hprog]
  refine Reach.mono (B := stepBound C (wOf C) S + (opCost (wOf C) S +
      ((if ℓ = 1 then stepBound C (wOf C) S else 0) + 5 * stepC (wOf C) S)))
    (Reach.seq (Reach.of_spec (hst k pos) ⟨h.ctx, by rw [h.w13]; omega,
    by rw [h.w13]; omega, by rw [h.w13, h.w14]; omega⟩ (fun s hs => hs) le_rfl) (fun s1 hs1 => ?_))
    (fun s hs => hs) ?_
  rotate_left
  · split_ifs <;> omega
  obtain ⟨hd1, hrf1, hc1, hk1, hstk1⟩ := hs1
  rw [h.w13] at hd1
  have e13 : s1.w 13 = ℓ := (keep19 hk1 13 (by decide)).trans h.w13
  have e14 : s1.w 14 = ℓ - 1 := (keep19 hk1 14 (by decide)).trans h.w14
  have e15 : s1.w 15 = fs.length + 1 := (keep19 hk1 15 (by decide)).trans h.w15
  have e16 : s1.w 16 = ℓ0 := (keep19 hk1 16 (by decide)).trans h.w16
  have estk : s1.stk = fs := hstk1.trans h.stk
  refine Reach.opSeq ⟨by unfold frameC; split_ifs <;> omega, by rw [estk]; omega⟩
    (Reach.mono (callChild_reach C xin S hin cb _ (hc1.withStk _) ℓ e13 hl1 e14
      (by simp [estk]; omega) (by simp [e15]; omega)) (fun s hs => ?_) le_rfl)
  obtain ⟨hcs, h16, hA, hB⟩ := hs
  simp only at h16 hA hB
  have hfr := frameC_mod b p (by omega)
  have hlt := frameC_lt4 b p (by omega)
  refine ⟨hcs, h16.trans e16, ?_⟩
  by_cases hℓ : ℓ = 1
  · obtain ⟨hs_stk, hs_dec, hs_rf, hs13, hs15⟩ := hA hℓ
    have hnf : newFrames ℓ (frameC b p) = [frameC b (p + 1)] := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;> simp [newFrames, hℓ, frameC]
    rw [hnf]
    refine ⟨by rw [hs_stk, estk], by rw [hs15, e15]; simp, by rw [hs13]; simp; omega, ?_,
      hrf1.trans hs_rf⟩
    rw [hs_dec, show decode C s1.dirty = _ from hd1]
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;>
      simp [transF, hℓ, frameC, stepFn, sgnOf, k, pos, cb] at hlt ⊢
  · obtain ⟨hs_stk, hs_d, hs13, hs15⟩ := hB hℓ
    have hnf : newFrames ℓ (frameC b p) = [frameC b (p + 1), frameC cb 0] := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;> simp [newFrames, hℓ, frameC, cb]
    rw [hnf]
    refine ⟨by rw [hs_stk, estk]; simp, by rw [hs15, e15]; simp,
      by rw [hs13]; simp; omega, ?_, by rw [hs_d]; exact hrf1⟩
    rw [hs_d, show decode C s1.dirty = _ from hd1]
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;>
      simp [transF, hℓ, frameC, stepFn, sgnOf, k, pos] at hlt ⊢
theorem phase2_reach (hst : HStep C xin S) (b : Bool)
    (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) (h : PhPre C xin S ℓ0 fs ℓ st) :
    Reach (C.encode xin) (wOf C) S (phase2 b) st
      (IterPost C xin ℓ0 fs ℓ (frameC b 2) st.dirty)
      (stepBound C (wOf C) S + 2 * stepC (wOf C) S) := by
  have hop := opCost_le_stepC (wOf C) S
  have hdl := depth_lt C
  have hd := h.hd
  have hl1 := h.l1
  have hls := h.lsum
  unfold phase2
  simp only [seqs]
  refine Reach.mono (B := stepBound C (wOf C) S + (opCost (wOf C) S + opCost (wOf C) S))
    (Reach.seq (Reach.of_spec (hst _ true) ⟨h.ctx, by rw [h.w13]; omega,
    by rw [h.w13]; omega, by rw [h.w13, h.w14]; omega⟩ (fun s hs => hs) le_rfl) (fun s1 hs1 => ?_))
    (fun s hs => hs) (by omega)
  obtain ⟨hd1, hrf1, hc1, hk1, hstk1⟩ := hs1
  rw [h.w13] at hd1
  have e13 : s1.w 13 = ℓ := (keep19 hk1 13 (by decide)).trans h.w13
  have e15 : s1.w 15 = fs.length + 1 := (keep19 hk1 15 (by decide)).trans h.w15
  have e16 : s1.w 16 = ℓ0 := (keep19 hk1 16 (by decide)).trans h.w16
  have estk : s1.stk = fs := hstk1.trans h.stk
  refine Reach.opSeq trivial (Reach.op trivial ?_)
  have hnf : newFrames ℓ (frameC b 2) = [] := by cases b <;> simp [newFrames, frameC]
  simp only [Op.apply]
  unfold IterPost
  rw [hnf, List.append_nil]
  refine ⟨((hc1.set' 13 (by decide) _ (Nat.mod_lt _ (by omega))).set' 15 (by decide) _
    (Nat.mod_lt _ (by omega))), ?_, ?_, ?_, ?_, ?_, hrf1⟩
  · simp [St.set, e16]
  · simp [St.set, estk]
  · simp [St.set, e15]
    rw [show fs.length + 1 + (2 ^ wOf C - 1) = fs.length + 2 ^ wOf C by omega]
    simp only [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [St.set, e13]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [set_dirty]
    rw [hd1]
    cases b <;> simp [transF, frameC, stepFn, sgnOf]
theorem PhPre.set18 {ℓ0 : ℕ} {fs : List ℕ} {ℓ : ℕ} {st : St} (h : PhPre C xin S ℓ0 fs ℓ st) (v : ℕ)
    (hv : v < 2 ^ wOf C) : PhPre C xin S ℓ0 fs ℓ (st.set 18 v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1.set' 18 (by decide) v hv, (set_w_ne st 18 16 v (by decide)).trans h2, h3, h4, h5,
    (set_w_ne st 18 13 v (by decide)).trans h6, (set_w_ne st 18 14 v (by decide)).trans h7,
    (set_w_ne st 18 15 v (by decide)).trans h8, h9, h10⟩
theorem dispatch_reach (hst : HStep C xin S) (hin : HIn C xin S) (b : Bool) (p : ℕ) (hp : p < 3)
    (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) (h : PhPre C xin S ℓ0 fs ℓ st)
    (h17 : st.w 17 = frameC b p) :
    Reach (C.encode xin) (wOf C) S (dispatch b) st
      (IterPost C xin ℓ0 fs ℓ (frameC b p) st.dirty)
      (stepBound C (wOf C) S + (if ℓ = 1 ∧ p < 2 then stepBound C (wOf C) S else 0) +
        10 * stepC (wOf C) S) := by
  have hop := opCost_le_stepC (wOf C) S
  have hct := ctlCost_le_stepC (wOf C) S
  have hW := pow_wOf_ge C
  have hfl : frameC b p < 8 := by cases b <;> simp [frameC] <;> omega
  have hpre : ∀ v, v < 2 ^ wOf C → PhPre C xin S ℓ0 fs ℓ (st.set 18 v) := fun v hv => PhPre.set18 C xin S h v hv
  unfold dispatch
  simp only [seqs]
  refine Reach.mono (B := opCost (wOf C) S + (ctlCost + (opCost (wOf C) S + (ctlCost +
      (stepBound C (wOf C) S + (if ℓ = 1 ∧ p < 2 then stepBound C (wOf C) S else 0) +
        6 * stepC (wOf C) S))))) ?_ (fun s hs => hs) (by omega)
  refine Reach.opSeq trivial ?_
  simp only [Op.apply, h17]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · refine Reach.mono (Reach.iteF (by cases b <;> simp [frameC, set_w_eq])
      (Reach.opSeq trivial (Reach.iteF ?_ (phase01_reach C xin S hst hin b 0 (by omega) ℓ0 fs ℓ _
        (PhPre.set18 C xin S (hpre (frameC b 0) (by omega)) ((st.set 18 (frameC b 0)).w 18 / 2)
          (by rw [set_w_eq]; omega)))))) (fun s hs => hs) ?_
    · cases b <;> simp [frameC, Op.apply, set_w_eq]
    · split_ifs <;> simp_all <;> omega
  · refine Reach.mono (Reach.iteT (by cases b <;> simp [frameC, set_w_eq])
      (phase01_reach C xin S hst hin b 1 (by omega) ℓ0 fs ℓ _ (hpre _ (by omega))))
      (fun s hs => hs) ?_
    · split_ifs <;> simp_all <;> omega
  · refine Reach.mono (Reach.iteF (by cases b <;> simp [frameC, set_w_eq])
      (Reach.opSeq trivial (Reach.iteT ?_ (phase2_reach C xin S hst b ℓ0 fs ℓ _
        (PhPre.set18 C xin S (hpre (frameC b 2) (by omega)) ((st.set 18 (frameC b 2)).w 18 / 2)
          (by rw [set_w_eq]; omega)))))) (fun s hs => hs) ?_
    · cases b <;> simp [frameC, Op.apply, set_w_eq]
    · simp; omega
def loopBody : Prog :=
  seqs [.op (.pop 17), .op (.copy 14 13), .op (.dec 14),
    .op (.copy 18 17), .op (.shr 18 18), .op (.shr 18 18),
    .ite 18 (dispatch true) (dispatch false), .op (.nez 18 15)]
theorem runA_eq (bwd : Bool) : runA bwd =
    seqs [.op (.eqz 18 16),
      .ite 18 (stepInProg (!bwd))
        (seqs [.op (.copy 13 16), .op (.push (frameC bwd 0)), setc 15 1, .op (.nez 18 15),
          .loop 18 loopBody])] := rfl
def preState (W : ℕ) (x : List Bool) (st : St) : St :=
  Op.apply x W (Op.apply x W (Op.apply x W (Op.apply x W (Op.apply x W
    (Op.apply x W st (.pop 17)) (.copy 14 13)) (.dec 14)) (.copy 18 17)) (.shr 18 18)) (.shr 18 18)
theorem preState_facts (W : ℕ) (x : List Bool) (st : St) (fs : List ℕ) (f : ℕ)
    (hs : st.stk = fs ++ [f]) :
    let s := preState W x st
    s.stk = fs ∧ s.dirty = st.dirty ∧ s.w 17 = f ∧ s.w 18 = f / 2 / 2 ∧
      s.w 14 = (st.w 13 + (2 ^ W - 1)) % 2 ^ W ∧ s.ia = st.ia ∧ s.da = st.da ∧
      (∀ i : Wd, i ≠ 14 → i ≠ 17 → i ≠ 18 → s.w i = st.w i) := by
  simp only [preState, Op.apply, St.set, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h14 h17 h18 => ?_⟩ <;>
    simp [Function.update_apply, *]
theorem frame_decomp (f : ℕ) (hf : FrameOK f) : f = frameC (decide (4 ≤ f)) (f % 4) := by
  obtain ⟨h1, h2⟩ := hf
  by_cases h : 4 ≤ f <;> simp [frameC, h] <;> omega
structure InvL (ℓ0 : ℕ) (bwd : Bool) (D0 : List Bool) (st : St) : Prop where
  ctx : Ctx C xin (wOf C) st
  w16 : st.w 16 = ℓ0
  frames : ∀ f ∈ st.stk, FrameOK f
  len : st.stk.length ≤ ℓ0
  w15 : st.w 15 = st.stk.length
  w13 : st.stk ≠ [] → st.w 13 + st.stk.length = ℓ0 + 1
  w18 : st.w 18 = if st.stk = [] then 0 else 1
  pnd : pend C xin ℓ0 st.stk (decode C st.dirty) = cookA C (NC C) xin ℓ0 (!bwd) (decode C D0)
  rf : RegFrame C D0 st.dirty
def uC : ℕ := stepBound C (wOf C) S + 20 * stepC (wOf C) S
theorem newFrames_ok (ℓ f : ℕ) (hf : FrameOK f) : ∀ g ∈ newFrames ℓ f, FrameOK g := by
  obtain ⟨h1, h2⟩ := hf
  intro g hg
  unfold newFrames at hg
  split_ifs at hg <;> simp at hg <;> rcases hg with rfl | rfl <;> simp [FrameOK] <;> omega
theorem newFrames_len (ℓ f : ℕ) (hl : 1 ≤ ℓ) : (newFrames ℓ f).length ≤ ℓ := by
  unfold newFrames; split_ifs <;> simp <;> omega
theorem body_reach (hst : HStep C xin S) (hin : HIn C xin S) (ℓ0 : ℕ) (bwd : Bool)
    (D0 : List Bool) (hd0 : ℓ0 ≤ C.depth) (hS : C.depth + 1 ≤ S) (st : St)
    (hI : InvL C xin ℓ0 bwd D0 st) (hb : st.w 18 % 2 = 1) :
    ∃ st' c, Run (C.encode xin) (wOf C) S loopBody st st' c ∧ InvL C xin ℓ0 bwd D0 st' ∧
      work (stepBound C (wOf C) S) (uC C S) ℓ0 st'.stk + c + ctlCost ≤
        work (stepBound C (wOf C) S) (uC C S) ℓ0 st.stk := by
  have hop := opCost_le_stepC (wOf C) S
  have hct := ctlCost_le_stepC (wOf C) S
  have hW := pow_wOf_ge C
  have hdl := depth_lt C
  have hne : st.stk ≠ [] := by
    intro e; have := hI.w18; rw [if_pos e] at this; omega
  set fs := st.stk.dropLast with hfs
  set f := st.stk.getLast hne with hf
  have hsplit : st.stk = fs ++ [f] := (List.dropLast_append_getLast hne).symm
  have hfok : FrameOK f := hI.frames f (List.getLast_mem hne)
  have hlen := hI.len
  have h13 := hI.w13 hne
  rw [hsplit] at hlen h13
  simp only [List.length_append, List.length_singleton] at hlen h13
  set ℓ := ℓ0 - fs.length with hℓ
  have hl1 : 1 ≤ ℓ := by omega
  have e13 : st.w 13 = ℓ := by omega
  obtain ⟨p6stk, p6d, p617, p618, p614, p6ia, p6da, p6w⟩ :=
    preState_facts (wOf C) (C.encode xin) st fs f hsplit
  set s6 := preState (wOf C) (C.encode xin) st with hs6
  have hPh : PhPre C xin S ℓ0 fs ℓ s6 :=
    { ctx := hI.ctx.of_words (fun i hi => p6w i (by intro e; subst e; simp at hi)
          (by intro e; subst e; simp at hi) (by intro e; subst e; simp at hi))
        (fun i => by
          by_cases e14 : i = 14
          · subst e14; rw [p614]; exact Nat.mod_lt _ (by omega)
          by_cases e17 : i = 17
          · subst e17; rw [p617]; have := hfok.2; omega
          by_cases e18 : i = 18
          · subst e18; rw [p618]; have := hfok.2; omega
          rw [p6w i e14 e17 e18]; exact hI.ctx.bound i) p6ia p6da p6d
      w16 := (p6w 16 (by decide) (by decide) (by decide)).trans hI.w16
      hd := hd0
      hS := hS
      stk := p6stk
      w13 := (p6w 13 (by decide) (by decide) (by decide)).trans e13
      w14 := by rw [p614, e13, show ℓ + (2 ^ wOf C - 1) = (ℓ - 1) + 2 ^ wOf C by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      w15 := by rw [p6w 15 (by decide) (by decide) (by decide), hI.w15, hsplit]; simp
      l1 := hl1
      lsum := by omega }
  have hfd := frame_decomp f hfok
  set b := decide (4 ≤ f)
  set p := f % 4
  have hp3 : p < 3 := hfok.1
  have hdisp := dispatch_reach C xin S hst hin b p hp3 ℓ0 fs ℓ s6 hPh (by rw [p617]; exact hfd)
  rw [← hfd] at hdisp
  have hpre_eq : loopBody = .seq (.op (.pop 17)) (.seq (.op (.copy 14 13)) (.seq (.op (.dec 14))
      (.seq (.op (.copy 18 17)) (.seq (.op (.shr 18 18)) (.seq (.op (.shr 18 18))
        (.seq (.ite 18 (dispatch true) (dispatch false)) (.op (.nez 18 15)))))))) := rfl
  have hR : Reach (C.encode xin) (wOf C) S loopBody st
      (fun s' => InvL C xin ℓ0 bwd D0 s' ∧ s'.stk = fs ++ newFrames ℓ f)
      (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S + (opCost (wOf C) S +
        (opCost (wOf C) S + (opCost (wOf C) S + ((stepBound C (wOf C) S +
          (if ℓ = 1 ∧ p < 2 then stepBound C (wOf C) S else 0) + 10 * stepC (wOf C) S +
            ctlCost) + opCost (wOf C) S))))))) := by
    rw [hpre_eq]
    refine Reach.opSeq (by simp [Op.Valid, hne]) (Reach.opSeq trivial (Reach.opSeq trivial
      (Reach.opSeq trivial (Reach.opSeq trivial (Reach.opSeq trivial ?_)))))
    refine Reach.seq (Q1 := IterPost C xin ℓ0 fs ℓ f s6.dirty) ?_ (fun s7 h7 => Reach.op trivial ?_)
    · have hb18 : s6.w 18 % 2 = if b then 1 else 0 := by
        rw [p618]; rw [hfd]; cases hb' : b <;> simp [frameC] <;> omega
      cases hbb : b
      · rw [hbb] at hdisp
        exact Reach.iteF (by change s6.w 18 % 2 = 0; rw [hb18, hbb]; rfl) hdisp
      · rw [hbb] at hdisp
        exact Reach.iteT (by change s6.w 18 % 2 = 1; rw [hb18, hbb]; rfl) hdisp
    · obtain ⟨hc7, h716, h7stk, h715, h713, h7dec, h7rf⟩ := h7
      simp only [Op.apply]
      refine ⟨⟨hc7.set' 18 (by decide) _ (by split_ifs <;> omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        by simp [h7stk]⟩
      · rw [set_w_ne _ _ _ _ (by decide)]; exact h716
      · simp only [set_stk, h7stk, List.mem_append]
        rintro g (hg | hg)
        · exact hI.frames g (by rw [hsplit]; exact List.mem_append_left _ hg)
        · exact newFrames_ok ℓ f hfok g hg
      · simp only [set_stk, h7stk, List.length_append]
        have := newFrames_len ℓ f hl1; omega
      · rw [set_w_ne _ _ _ _ (by decide)]; simpa [h7stk] using h715
      · intro _; rw [set_w_ne _ _ _ _ (by decide)]; simpa [h7stk] using h713
      · rw [set_w_eq, set_stk, h715, h7stk]
        by_cases e : fs ++ newFrames ℓ f = []
        · rw [e]; rfl
        · rw [if_neg e, if_neg (fun h => e (List.eq_nil_of_length_eq_zero h))]
      · simp only [set_stk, set_dirty, h7stk, h7dec, p6d]
        rw [pend_step C xin ℓ0 fs f ℓ hfok hℓ.symm hl1, ← hsplit]; exact hI.pnd
      · simp only [set_dirty]; rw [p6d] at h7rf; exact hI.rf.trans h7rf
  obtain ⟨st', c, hr, ⟨hI', hstk'⟩, hc⟩ := hR
  refine ⟨st', c, hr, hI', ?_⟩
  have hws := work_step (stepBound C (wOf C) S) (uC C S) ℓ0 fs f ℓ hfok hℓ.symm hl1
  rw [hstk', hsplit]
  have hit : iterC (stepBound C (wOf C) S) (uC C S) ℓ f =
      uC C S + (if ℓ = 1 ∧ p < 2 then stepBound C (wOf C) S else 0) := rfl
  rw [hit] at hws
  unfold uC at hws ⊢
  split_ifs at hc hws <;> omega
theorem runA_spec_of (hst : HStep C xin S) (hin : HIn C xin S) (bwd : Bool)
    (hS : C.depth + 1 ≤ S) :
    Spec (C.encode xin) (wOf C) S (runA bwd)
      (fun st => Ctx C xin (wOf C) st ∧ st.w 16 ≤ C.depth ∧ st.stk = [])
      (fun st st' =>
        decode C st'.dirty = cookA C (NC C) xin (st.w 16) (!bwd) (decode C st.dirty) ∧
        RegFrame C st.dirty st'.dirty ∧ Ctx C xin (wOf C) st' ∧ st'.stk = [] ∧
        st'.w 16 = st.w 16)
      (fun st => 2 ^ (st.w 16 + 2) * (stepBound C (wOf C) S + 100 * stepC (wOf C) S)) := by
  intro st ⟨hc, hd, hstk⟩
  have hop := opCost_le_stepC (wOf C) S
  have hct := ctlCost_le_stepC (wOf C) S
  have hW := pow_wOf_ge C
  have hdl := depth_lt C
  set ℓ0 := st.w 16 with hℓ0
  set sb := stepBound C (wOf C) S
  set sc := stepC (wOf C) S
  have hP : 1 ≤ 2 ^ ℓ0 := Nat.one_le_two_pow
  have hP4 : 2 ^ (ℓ0 + 2) = 4 * 2 ^ ℓ0 := by rw [pow_add]; ring
  rw [runA_eq]
  simp only [seqs]
  by_cases h0 : ℓ0 = 0
  · refine Reach.mono (B := opCost (wOf C) S + (sb + ctlCost))
      (Reach.opSeq trivial (Reach.iteT ?_ (Reach.of_spec (hin (!bwd))
        (hc.set' 18 (by decide) _ (by split_ifs <;> omega)) (fun s hs => hs) le_rfl)))
      (fun s hs => ?_) ?_
    · simp [Op.apply, set_w_eq, ← hℓ0, h0]
    · obtain ⟨hd1, hrf, hcs, hk, hstk'⟩ := hs
      refine ⟨?_, hrf, hcs, by rw [hstk']; exact hstk, by rw [keep19 hk 16 (by decide)]; rfl⟩
      have h0' : st.w 16 = 0 := h0
      rw [hd1, h0']
      simp only [set_dirty]
      cases bwd <;> simp [cookA, sgnOf]
    · rw [hP4]; nlinarith
  · have hfr : FrameOK (frameC bwd 0) := frameC_ok bwd 0 (by omega)
    have hwi : work sb (uC C S) ℓ0 [frameC bwd 0] = Fz sb (uC C S) ℓ0 := by
      cases bwd <;> simp [work, Gf, frameC]
    have hmain : Reach (C.encode xin) (wOf C) S
        (.seq (.op (.eqz 18 16)) (.ite 18 (stepInProg (!bwd))
          (.seq (.op (.copy 13 16)) (.seq (.op (.push (frameC bwd 0))) (.seq (setc 15 1)
            (.seq (.op (.nez 18 15)) (.loop 18 loopBody))))))) st
        (fun s => InvL C xin ℓ0 bwd st.dirty s ∧ s.w 18 % 2 = 0)
        (opCost (wOf C) S + ((opCost (wOf C) S + (opCost (wOf C) S +
          ((1 + 2) * sc + (opCost (wOf C) S + (Fz sb (uC C S) ℓ0 + ctlCost))))) + ctlCost)) := by
      refine Reach.opSeq (by exact trivial) ?_
      refine Reach.iteF (by simp [Op.apply, set_w_eq, ← hℓ0, h0]) ?_
      refine Reach.opSeq (by exact trivial) ?_
      refine Reach.opSeq ?_ ?_
      · simp only [Op.Valid, Op.apply, set_stk, hstk, List.length_nil]
        exact ⟨by unfold frameC; split_ifs <;> omega, by omega⟩
      refine Reach.seq (Reach.of_spec (setc_spec (x := C.encode xin) (S := S) 15 1 (by omega))
          trivial (fun s hs => hs) le_rfl) (fun s4 h4 => ?_)
      refine Reach.opSeq (by exact trivial) ?_
      refine Reach.mono (Reach.loop (Inv := InvL C xin ℓ0 bwd st.dirty)
        (Φ := fun s => work sb (uC C S) ℓ0 s.stk)
        (fun s hs hb => body_reach C xin S hst hin ℓ0 bwd st.dirty hd hS s hs hb) _ ?_)
        (fun s hs => hs) ?_
      · subst h4
        simp only [Op.apply]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine (((((hc.set' 18 (by decide) _ (by split_ifs <;> omega)).set' 13 (by decide) _
            ?_).withStk _).set' 15 (by decide) 1 (by omega)).set' 18 (by decide) _
            (by split_ifs <;> omega))
          simp [St.set, Function.update_apply]; omega
        · simp [St.set, Function.update_apply]; exact hℓ0.symm
        · simp [St.set, hstk, hfr]
        · simp [St.set, hstk]; omega
        · simp [St.set, Function.update_apply, hstk]
        · intro _; simp [St.set, Function.update_apply, hstk]; exact hℓ0.symm
        · simp [St.set, Function.update_apply, hstk]
        · simp [St.set, hstk, pend, restF, frameC_mod bwd 0 (by omega)]
          cases bwd <;> simp [frameC]
        · exact RegFrame.refl C _
      · subst h4; simp only [Op.apply, set_stk, hstk, List.nil_append, hwi, le_refl]
    refine Reach.mono hmain (fun s hs => ?_) ?_
    · obtain ⟨hI, hb⟩ := hs
      have he : s.stk = [] := by
        by_contra e; have := hI.w18; rw [if_neg e] at this; omega
      have hp := hI.pnd
      rw [he] at hp
      simp only [pend] at hp
      exact ⟨by rw [hp], hI.rf, hI.ctx, he, hI.w16⟩
    · have hF := Fz_le sb (uC C S) ℓ0
      unfold uC at hF ⊢
      rw [hP4]
      nlinarith
end
end CS494
end


