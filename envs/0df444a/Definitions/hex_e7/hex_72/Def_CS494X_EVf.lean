-- Prove2me | Definitions.hex_e7.hex_72.Def_CS494X_EVf
-- name    : CS494X_EVf
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:06:24.038913+00:00
-- url     : https://prove2.me/theorems/e772b794-8c95-5dcf-a26c-e5cb17e49c30
-- title:
--   Catalytic sorting machine library, part EVf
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
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace CS494S
namespace EV
namespace EVF
def DReach (x : List Bool) (W S : ℕ) (Pr : Prog) (st : St) (Q : St → Prop) (B : ℕ) : Prop :=
  ∃ st' c, Run x W S Pr st st' c ∧ Q st' ∧ c ≤ B
namespace DReach
variable {x : List Bool} {W S : ℕ}
theorem mono {Pr : Prog} {st : St} {Q Q' : St → Prop} {B B' : ℕ} (h : DReach x W S Pr st Q B)
    (hQ : ∀ s, Q s → Q' s) (hB : B ≤ B') : DReach x W S Pr st Q' B' := by
  obtain ⟨s, c, hr, hq, hc⟩ := h
  exact ⟨s, c, hr, hQ s hq, hc.trans hB⟩
theorem seq {Pr Pr' : Prog} {st : St} {Q1 Q2 : St → Prop} {B1 B2 : ℕ}
    (h1 : DReach x W S Pr st Q1 B1) (h2 : ∀ s, Q1 s → DReach x W S Pr' s Q2 B2) :
    DReach x W S (.seq Pr Pr') st Q2 (B1 + B2) := by
  obtain ⟨s, c, hr, hq, hc⟩ := h1
  obtain ⟨s', c', hr', hq', hc'⟩ := h2 s hq
  exact ⟨s', c + c', Run.seq hr hr', hq', Nat.add_le_add hc hc'⟩
theorem op {o : Op} {st : St} {Q : St → Prop} (hv : o.Valid S st) (hq : Q (o.apply x W st)) :
    DReach x W S (.op o) st Q (opCost W S) :=
  ⟨_, _, Run.op hv, hq, le_rfl⟩
theorem opSeq {o : Op} {Pr : Prog} {st : St} {Q : St → Prop} {B : ℕ} (hv : o.Valid S st)
    (h : DReach x W S Pr (o.apply x W st) Q B) :
    DReach x W S (.seq (.op o) Pr) st Q (opCost W S + B) :=
  seq (op (Q := fun s => s = o.apply x W st) hv rfl) (fun s hs => hs ▸ h)
theorem iteT {k : Wd} {Pr Pr' : Prog} {st : St} {Q : St → Prop} {B : ℕ} (hk : st.w k % 2 = 1)
    (h : DReach x W S Pr st Q B) : DReach x W S (.ite k Pr Pr') st Q (B + ctlCost) := by
  obtain ⟨s, c, hr, hq, hc⟩ := h
  exact ⟨s, c + ctlCost, Run.iteT hk hr, hq, by omega⟩
theorem iteF {k : Wd} {Pr Pr' : Prog} {st : St} {Q : St → Prop} {B : ℕ} (hk : st.w k % 2 = 0)
    (h : DReach x W S Pr' st Q B) : DReach x W S (.ite k Pr Pr') st Q (B + ctlCost) := by
  obtain ⟨s, c, hr, hq, hc⟩ := h
  exact ⟨s, c + ctlCost, Run.iteF hk hr, hq, by omega⟩
theorem of_spec {Pr : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (h : Spec x W S Pr pre post cost) {st : St} (hp : pre st) {Q : St → Prop} {B : ℕ}
    (hQ : ∀ s, post st s → Q s) (hB : cost st ≤ B) : DReach x W S Pr st Q B := by
  obtain ⟨s, c, hr, hq, hc⟩ := h st hp
  exact ⟨s, c, hr, hQ s hq, hc.trans hB⟩
theorem loop {k : Wd} {Pr : Prog} {Inv : St → Prop} {Φ : St → ℕ}
    (hbody : ∀ st, Inv st → st.w k % 2 = 1 →
      ∃ st' c, Run x W S Pr st st' c ∧ Inv st' ∧ Φ st' + c + ctlCost ≤ Φ st) :
    ∀ st, Inv st → DReach x W S (.loop k Pr) st (fun s => Inv s ∧ s.w k % 2 = 0)
      (Φ st + ctlCost) := by
  intro st hst
  suffices H : ∀ n, ∀ st, Φ st ≤ n → Inv st →
      DReach x W S (.loop k Pr) st (fun s => Inv s ∧ s.w k % 2 = 0) (Φ st + ctlCost) from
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
end DReach
section
variable (C : VC) (iv : ℕ → ℕ → Bool)
def restF (ℓ f : ℕ) : MRegs → MRegs :=
  if f % 4 = 0 then mcook C iv ℓ (decide (4 ≤ f))
  else if f % 4 = 1 then
    (if f < 4 then fun ρ => mV C 1 ℓ (mcook C iv (ℓ - 1) true (mIII C 1 ℓ ρ))
     else fun ρ => mI C (-1) ℓ (mcook C iv (ℓ - 1) true (mIII C (-1) ℓ ρ)))
  else (if f < 4 then mV C 1 ℓ else mI C (-1) ℓ)
def pend : ℕ → List ℕ → MRegs → MRegs
  | _, [], ρ => ρ
  | ℓ, f :: fs, ρ => restF C iv ℓ f (pend (ℓ - 1) fs ρ)
theorem pend_append (fs : List ℕ) (f : ℕ) (ℓ : ℕ) (ρ : MRegs) :
    pend C iv ℓ (fs ++ [f]) ρ = pend C iv ℓ fs (restF C iv (ℓ - fs.length) f ρ) := by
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
def transF (ℓ f : ℕ) (ρ : MRegs) : MRegs :=
  if f % 4 = 0 then
    (let ρ1 := if f < 4 then mI C 1 ℓ ρ else mV C (-1) ℓ ρ
     if ℓ = 1 then mIn C 1 iv ρ1 else ρ1)
  else if f % 4 = 1 then
    (let ρ1 := mIII C (if f < 4 then 1 else -1) ℓ ρ
     if ℓ = 1 then mIn C (-1) iv ρ1 else ρ1)
  else (if f < 4 then mV C 1 ℓ ρ else mI C (-1) ℓ ρ)
theorem pend_append2 (fs : List ℕ) (f g : ℕ) (ℓ : ℕ) (ρ : MRegs) :
    pend C iv ℓ (fs ++ [f, g]) ρ =
      pend C iv ℓ fs (restF C iv (ℓ - fs.length) f (restF C iv (ℓ - fs.length - 1) g ρ)) := by
  rw [show fs ++ [f, g] = (fs ++ [f]) ++ [g] by simp, pend_append, pend_append]
  simp only [List.length_append, List.length_singleton]
  rw [show ℓ - (fs.length + 1) = ℓ - fs.length - 1 by omega]
theorem pend_step (ℓ0 : ℕ) (fs : List ℕ) (f ℓ : ℕ) (hf : FrameOK f) (hℓ : ℓ0 - fs.length = ℓ)
    (hl : 1 ≤ ℓ) (ρ : MRegs) :
    pend C iv ℓ0 (fs ++ newFrames ℓ f) (transF C iv ℓ f ρ) = pend C iv ℓ0 (fs ++ [f]) ρ := by
  rw [pend_append, hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨hf1, hf2⟩ := hf
  have hcases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [newFrames, transF, restF, pend_append, hℓ, mcook]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm1 : k + 1 + 1 ≠ 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [newFrames, transF, restF, pend_append2, hℓ, mcook]
theorem restF_cong (W κ : ℕ) (hd : DvdOK C W κ) (ℓ f : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ C.depth)
    {ρ ρ' : MRegs} (h : MCong C W κ ρ ρ') : MCong C W κ (restF C iv ℓ f ρ) (restF C iv ℓ f ρ') := by
  unfold restF
  split_ifs
  · exact mcook_cong' C iv W κ hd ℓ hℓ _ h
  · exact mV_cong C W κ hd _ ℓ h1 hℓ (mcook_cong' C iv W κ hd (ℓ - 1) (by omega) _
      (mIII_cong C W κ hd _ ℓ h1 hℓ h))
  · exact mI_cong C W κ hd _ ℓ h1 hℓ (mcook_cong' C iv W κ hd (ℓ - 1) (by omega) _
      (mIII_cong C W κ hd _ ℓ h1 hℓ h))
  · exact mV_cong C W κ hd _ ℓ h1 hℓ h
  · exact mI_cong C W κ hd _ ℓ h1 hℓ h
theorem pend_cong (W κ : ℕ) (hd : DvdOK C W κ) (fs : List ℕ) (ℓ : ℕ) (hlen : fs.length ≤ ℓ)
    (hℓ : ℓ ≤ C.depth) {ρ ρ' : MRegs} (h : MCong C W κ ρ ρ') :
    MCong C W κ (pend C iv ℓ fs ρ) (pend C iv ℓ fs ρ') := by
  induction fs generalizing ℓ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.length_cons] at hlen
    exact restF_cong C iv W κ hd ℓ f (by omega) hℓ (ih (ℓ - 1) (by omega) (by omega))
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
end
end EVF
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494S
namespace EV
namespace EVF
open CatalyticSorting494.Sorting
theorem set_w_ne (st : St) (d i : Wd) (v : ℕ) (h : i ≠ d) : (st.set d v).w i = st.w i :=
  Function.update_of_ne h _ _
theorem set_w_eq (st : St) (d : Wd) (v : ℕ) : (st.set d v).w d = v :=
  Function.update_self _ _ _
@[simp] theorem set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
@[simp] theorem set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
def EW (i : Wd) : Prop := i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 107
def KD (i : Wd) : Prop := i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 73 ∨ i.val = 107
section
variable (P : EP)
theorem frameR (D : List Bool) : P.frame D D := ⟨rfl, fun _ _ => rfl⟩
theorem frameT {D1 D2 D3 : List Bool} (h1 : P.frame D1 D2) (h2 : P.frame D2 D3) :
    P.frame D1 D3 :=
  ⟨h2.1.trans h1.1, fun p hp => (h2.2 p hp).trans (h1.2 p hp)⟩
theorem congT {a b c : MRegs} (h1 : P.cong a b) (h2 : P.cong b c) : P.cong a c :=
  fun n => (h1 n).trans (h2 n)
theorem congR (a : MRegs) : P.cong a a := fun _ => Int.ModEq.refl _
theorem dvdOK (hP : EHyp P) : DvdOK P.C P.W P.κ := ⟨hP.κ_le.2, hP.md_dvdW, hP.md_dvdV⟩
theorem ectx_of (hP : EHyp P) {st st' : St} (h : ECtx P st) (hw : ∀ i : Wd, EW i → st'.w i = st.w i)
    (hb : ∀ i, st'.w i < 2 ^ P.W) (hd : st'.dirty.length = st.dirty.length) : ECtx P st' where
  inv := hP.inv_stable st st' (fun i hi => hw i (Or.inl hi)) hd h.inv
  bound := hb
  dlen := hd.trans h.dlen
  w16 := (hw 16 (by unfold EW; decide)).trans h.w16
  w17 := (hw 17 (by unfold EW; decide)).trans h.w17
  w18 := (hw 18 (by unfold EW; decide)).trans h.w18
  w19 := (hw 19 (by unfold EW; decide)).trans h.w19
  w20 := (hw 20 (by unfold EW; decide)).trans h.w20
  w64 := (hw 64 (by unfold EW; decide)).trans h.w64
  w65 := (hw 65 (by unfold EW; decide)).trans h.w65
  w66 := (hw 66 (by unfold EW; decide)).trans h.w66
  w67 := (hw 67 (by unfold EW; decide)).trans h.w67
  w68 := (hw 68 (by unfold EW; decide)).trans h.w68
  w69 := (hw 69 (by unfold EW; decide)).trans h.w69
  w107 := (hw 107 (by unfold EW; decide)).trans h.w107
theorem ectx_set (hP : EHyp P) {st : St} (h : ECtx P st) (d : Wd) (hd : 70 ≤ d.val) (hd' : d.val ≠ 107) (v : ℕ)
    (hv : v < 2 ^ P.W) : ECtx P (st.set d v) := by
  refine ectx_of P hP h (fun i hi => set_w_ne _ _ _ _ ?_) (fun i => ?_) rfl
  · intro e; subst e; unfold EW at hi; omega
  · by_cases e : i = d
    · subst e; rw [set_w_eq]; exact hv
    · rw [set_w_ne _ _ _ _ e]; exact h.bound i
theorem ectx_stk (hP : EHyp P) {st : St} (h : ECtx P st) (l : List ℕ) : ECtx P { st with stk := l } :=
  ectx_of P hP h (fun _ _ => rfl) h.bound rfl
theorem hdl (hP : EHyp P) : P.C.depth + 32 < 2 ^ P.W := by
  have hs := hP.space
  have hl := hP.len_lt
  have hk := hP.κ_le.1
  unfold evalSpace at hs
  have a1 : 2 ≤ 2 ^ (Nat.log 2 P.W + 1) := by
    have := Nat.one_le_two_pow (n := Nat.log 2 P.W); rw [pow_succ]; omega
  have a2 : 1 ≤ 2 ^ P.LS := Nat.one_le_two_pow
  have a3 : 16 * (P.C.depth + 1) ≤ 16 * P.κ * 2 ^ P.LS * (P.C.depth + 1) := by
    have : 1 ≤ P.κ * 2 ^ P.LS := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have a4 : 2 * (16 * (P.C.depth + 1)) ≤
      2 ^ (Nat.log 2 P.W + 1) * (16 * P.κ * 2 ^ P.LS * (P.C.depth + 1) + P.HP) := by
    calc 2 * (16 * (P.C.depth + 1)) ≤ 2 ^ (Nat.log 2 P.W + 1) * (16 * (P.C.depth + 1)) :=
          Nat.mul_le_mul_right _ a1
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  omega
theorem opC_le : opCost P.W P.S ≤ P.stepC := by unfold EP.stepC; omega
theorem ctlC_le : ctlCost ≤ P.stepC := by unfold EP.stepC; omega
theorem callChild_reach (hP : EHyp P) (hin : HInE P) (cb : Bool) (st0 st : St) (hc : ECtx P st)
    (hk : ∀ i, KD i → st.w i = st0.w i) (ℓ : ℕ) (h70 : st.w 70 = ℓ) (h1 : 1 ≤ ℓ)
    (h71 : st.w 71 = ℓ - 1) (hlen : st.stk.length + 1 ≤ P.S) (h72 : st.w 72 + 1 < 2 ^ P.W) :
    DReach P.x P.W P.S (callChild P.ds cb) st (fun st' =>
      ECtx P st' ∧ (∀ i, KD i → st'.w i = st0.w i) ∧
      (ℓ = 1 → st'.stk = st.stk ∧
        P.cong (P.dec st'.dirty) (mIn P.C (sg (!cb)) P.iv (P.dec st.dirty)) ∧
        P.frame st.dirty st'.dirty ∧ st'.w 70 = 1 ∧ st'.w 72 = st.w 72) ∧
      (ℓ ≠ 1 → st'.stk = st.stk ++ [frameC cb 0] ∧ st'.dirty = st.dirty ∧
        st'.w 70 = ℓ - 1 ∧ st'.w 72 = st.w 72 + 1))
      ((if ℓ = 1 then P.stepBound else 0) + 5 * P.stepC) := by
  have hop := opC_le P
  have hct := ctlC_le P
  have hdl := hdl P hP
  unfold callChild
  simp only [seqs]
  by_cases hℓ : ℓ = 1
  · subst hℓ
    refine DReach.mono (DReach.opSeq trivial (DReach.iteT ?_ (DReach.of_spec (hin (!cb)) ?_
      (fun s hs => ?_) le_rfl))) (fun s hs => hs) ?_
    · simp [Op.apply, set_w_eq, h71]
    · exact ectx_set P hP hc 75 (by decide) (by decide) _ (by split_ifs <;> omega)
    · obtain ⟨hd, hrf, hcs, hkp, hstk⟩ := hs
      have e : ∀ i : Wd, i ≠ 75 → (Op.apply P.x P.W st (Op.eqz 75 71)).w i = st.w i :=
        fun i h => set_w_ne _ _ _ _ h
      refine ⟨hcs, fun i hi => ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => absurd rfl h⟩
      · rw [hkp i (by unfold KD at hi; omega), e i (by
          intro e; subst e; unfold KD at hi; simp at hi)]; exact hk i hi
      · rw [hstk]; rfl
      · exact hd
      · exact hrf
      · rw [hkp 70 (by decide), e 70 (by decide)]; exact h70
      · rw [hkp 72 (by decide), e 72 (by decide)]
    · simp; omega
  · refine DReach.mono (DReach.opSeq trivial (DReach.iteF ?_ (DReach.opSeq ?_
      (DReach.opSeq trivial (DReach.op trivial ?_))))) (fun s hs => hs) ?_
    · have : ℓ - 1 ≠ 0 := by omega
      simp [Op.apply, set_w_eq, h71, this]
    · simp only [Op.Valid, Op.apply, set_stk]
      refine ⟨by unfold frameC; split_ifs <;> omega, by omega⟩
    · simp only [Op.apply]
      refine ⟨?_, ?_, fun h => absurd h hℓ, fun _ => ⟨?_, rfl, ?_, ?_⟩⟩
      · refine ectx_set P hP (ectx_set P hP (ectx_stk P hP (ectx_set P hP hc 75 (by decide)
          (by decide) _ (by split_ifs <;> omega)) _) 70 (by decide) (by decide) _ (hc.bound 71))
          72 (by decide) (by decide) _ (Nat.mod_lt _ (by omega))
      · intro i hi
        have h75 : i ≠ 75 := by intro e; subst e; unfold KD at hi; simp at hi
        have h70' : i ≠ 70 := by intro e; subst e; unfold KD at hi; simp at hi
        have h72' : i ≠ 72 := by intro e; subst e; unfold KD at hi; simp at hi
        simp [St.set, Function.update_apply, h75, h70', h72']
        exact hk i hi
      · simp [St.set]
      · simp [St.set, h71]
      · simp [St.set]
        exact Nat.mod_eq_of_lt h72
    · simp [hℓ]; omega
theorem frameC_mod (b : Bool) (p : ℕ) (hp : p < 4) : frameC b p % 4 = p := by
  cases b <;> simp [frameC] <;> omega
theorem frameC_lt4 (b : Bool) (p : ℕ) (hp : p < 4) : frameC b p < 4 ↔ b = false := by
  cases b <;> simp [frameC] <;> omega
theorem frameC_ok (b : Bool) (p : ℕ) (hp : p < 3) : FrameOK (frameC b p) := by
  cases b <;> simp [frameC, FrameOK] <;> omega
structure PhPre (st0 : St) (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) : Prop where
  ctx : ECtx P st
  kp : ∀ i, KD i → st.w i = st0.w i
  hd : ℓ0 ≤ P.C.depth
  stk : st.stk = fs
  w70 : st.w 70 = ℓ
  w71 : st.w 71 = ℓ - 1
  w72 : st.w 72 = fs.length + 1
  l1 : 1 ≤ ℓ
  lsum : ℓ + fs.length = ℓ0
def IterPost (st0 : St) (ℓ0 : ℕ) (fs : List ℕ) (ℓ f : ℕ) (D : List Bool) (st' : St) : Prop :=
  ECtx P st' ∧ (∀ i, KD i → st'.w i = st0.w i) ∧ st'.stk = fs ++ newFrames ℓ f ∧
    st'.w 72 = (fs ++ newFrames ℓ f).length ∧ st'.w 70 + (fs ++ newFrames ℓ f).length = ℓ0 + 1 ∧
    P.cong (P.dec st'.dirty) (transF P.C P.iv ℓ f (P.dec D)) ∧ P.frame D st'.dirty
theorem keepS {st st' : St} (h : KeepStep st st') (i : Wd)
    (hi : i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) : st'.w i = st.w i := h i hi
theorem phase01_reach (hP : EHyp P) (hst : HStepE P) (hin : HInE P) (b : Bool) (p : ℕ) (hp : p < 2)
    (st0 : St) (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) (h : PhPre P st0 ℓ0 fs ℓ st) :
    DReach P.x P.W P.S (if p = 0 then phase0 P.ds b else phase1 P.ds b) st
      (IterPost P st0 ℓ0 fs ℓ (frameC b p) st.dirty)
      (P.stepBound + (if ℓ = 1 then P.stepBound else 0) + 6 * P.stepC) := by
  have hop := opC_le P
  have hdl := hdl P hP
  have hd := h.hd
  have hS := hP.depth_S
  have hl1 := h.l1
  have hls := h.lsum
  let k : Kind := if p = 0 then (if b then .V else .I) else .III
  let cb : Bool := if p = 0 then false else true
  have hprog : (if p = 0 then phase0 P.ds b else phase1 P.ds b) =
      .seq (stepProg P.ds k (!b)) (.seq (.op (.push (frameC b (p + 1)))) (callChild P.ds cb)) := by
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl
  rw [hprog]
  refine DReach.mono (B := P.stepBound + (opCost P.W P.S +
      ((if ℓ = 1 then P.stepBound else 0) + 5 * P.stepC)))
    (DReach.seq (DReach.of_spec (hst k (!b)) ⟨h.ctx, by rw [h.w70]; omega,
    by rw [h.w70]; omega, by rw [h.w70, h.w71]; omega⟩ (fun s hs => hs) le_rfl)
      (fun s1 hs1 => ?_)) (fun s hs => hs) ?_
  rotate_left
  · split_ifs <;> omega
  obtain ⟨hd1, hrf1, hc1, hk1, hstk1⟩ := hs1
  rw [h.w70] at hd1
  have e70 : s1.w 70 = ℓ := (keepS hk1 70 (by decide)).trans h.w70
  have e71 : s1.w 71 = ℓ - 1 := (keepS hk1 71 (by decide)).trans h.w71
  have e72 : s1.w 72 = fs.length + 1 := (keepS hk1 72 (by decide)).trans h.w72
  have ekp : ∀ i, KD i → s1.w i = st0.w i := fun i hi =>
    (keepS hk1 i (by unfold KD at hi; omega)).trans (h.kp i hi)
  have estk : s1.stk = fs := hstk1.trans h.stk
  refine DReach.opSeq ⟨by unfold frameC; split_ifs <;> omega, by rw [estk]; omega⟩
    (DReach.mono (callChild_reach P hP hin cb st0 _
      (ectx_stk P hP hc1 (s1.stk ++ [frameC b (p + 1)])) ekp ℓ e70 hl1 e71
      (by simp [estk]; omega) (by simp [e72]; omega)) (fun s hs => ?_) le_rfl)
  obtain ⟨hcs, hkp, hA, hB⟩ := hs
  simp only at hA hB
  refine ⟨hcs, hkp, ?_⟩
  by_cases hℓ : ℓ = 1
  · obtain ⟨hs_stk, hs_dec, hs_rf, hs70, hs72⟩ := hA hℓ
    have hnf : newFrames ℓ (frameC b p) = [frameC b (p + 1)] := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;> simp [newFrames, hℓ, frameC]
    rw [hnf]
    refine ⟨by rw [hs_stk, estk], by rw [hs72, e72]; simp, by rw [hs70]; simp; omega, ?_,
      frameT P hrf1 hs_rf⟩
    refine congT P hs_dec ?_
    have hc2 := mIn_cong P.C P.iv P.W P.κ (sg (!cb)) hd1
    refine congT P hc2 ?_
    have : mIn P.C (sg (!cb)) P.iv (mstep P.C k (!b) ℓ (P.dec st.dirty)) =
        transF P.C P.iv ℓ (frameC b p) (P.dec st.dirty) := by
      subst hℓ
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;>
        simp [transF, frameC, mstep, sg, k, cb]
    rw [this]; exact congR P _
  · obtain ⟨hs_stk, hs_d, hs70, hs72⟩ := hB hℓ
    have hnf : newFrames ℓ (frameC b p) = [frameC b (p + 1), frameC cb 0] := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;>
        simp [newFrames, hℓ, frameC, cb]
    rw [hnf]
    refine ⟨by rw [hs_stk, estk]; simp, by rw [hs72, e72]; simp,
      by rw [hs70]; simp; omega, ?_, by rw [hs_d]; exact hrf1⟩
    rw [hs_d]
    refine congT P hd1 ?_
    have : mstep P.C k (!b) ℓ (P.dec st.dirty) =
        transF P.C P.iv ℓ (frameC b p) (P.dec st.dirty) := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases b <;>
        simp [transF, frameC, mstep, sg, k, hℓ]
    rw [this]; exact congR P _
theorem phase2_reach (hP : EHyp P) (hst : HStepE P) (b : Bool)
    (st0 : St) (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) (h : PhPre P st0 ℓ0 fs ℓ st) :
    DReach P.x P.W P.S (phase2 P.ds b) st
      (IterPost P st0 ℓ0 fs ℓ (frameC b 2) st.dirty)
      (P.stepBound + 2 * P.stepC) := by
  have hop := opC_le P
  have hdl := hdl P hP
  have hd := h.hd
  have hl1 := h.l1
  have hls := h.lsum
  unfold phase2
  simp only [seqs]
  refine DReach.mono (B := P.stepBound + (opCost P.W P.S + opCost P.W P.S))
    (DReach.seq (DReach.of_spec (hst _ (!b)) ⟨h.ctx, by rw [h.w70]; omega,
    by rw [h.w70]; omega, by rw [h.w70, h.w71]; omega⟩ (fun s hs => hs) le_rfl)
      (fun s1 hs1 => ?_)) (fun s hs => hs) (by omega)
  obtain ⟨hd1, hrf1, hc1, hk1, hstk1⟩ := hs1
  rw [h.w70] at hd1
  have e70 : s1.w 70 = ℓ := (keepS hk1 70 (by decide)).trans h.w70
  have e72 : s1.w 72 = fs.length + 1 := (keepS hk1 72 (by decide)).trans h.w72
  have ekp : ∀ i, KD i → s1.w i = st0.w i := fun i hi =>
    (keepS hk1 i (by unfold KD at hi; omega)).trans (h.kp i hi)
  have estk : s1.stk = fs := hstk1.trans h.stk
  refine DReach.opSeq trivial (DReach.op trivial ?_)
  have hnf : newFrames ℓ (frameC b 2) = [] := by cases b <;> simp [newFrames, frameC]
  simp only [Op.apply]
  unfold IterPost
  rw [hnf, List.append_nil]
  refine ⟨ectx_set P hP (ectx_set P hP hc1 70 (by decide) (by decide) _ (Nat.mod_lt _ (by omega)))
    72 (by decide) (by decide) _ (Nat.mod_lt _ (by omega)), ?_, ?_, ?_, ?_, ?_, hrf1⟩
  · intro i hi
    have h70' : i ≠ 70 := by intro e; subst e; unfold KD at hi; simp at hi
    have h72' : i ≠ 72 := by intro e; subst e; unfold KD at hi; simp at hi
    rw [set_w_ne _ _ _ _ h72', set_w_ne _ _ _ _ h70']; exact ekp i hi
  · simp [St.set, estk]
  · simp [St.set, e72]
    rw [show fs.length + 1 + (2 ^ P.W - 1) = fs.length + 2 ^ P.W by omega]
    simp only [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [St.set, e70]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [set_dirty]
    refine congT P hd1 ?_
    have : mstep P.C (if b then .I else .V) (!b) ℓ (P.dec st.dirty) =
        transF P.C P.iv ℓ (frameC b 2) (P.dec st.dirty) := by
      cases b <;> simp [transF, frameC, mstep, sg]
    rw [this]; exact congR P _
theorem PhPre.set75 (hP : EHyp P) {st0 : St} {ℓ0 : ℕ} {fs : List ℕ} {ℓ : ℕ} {st : St}
    (h : PhPre P st0 ℓ0 fs ℓ st) (v : ℕ) (hv : v < 2 ^ P.W) : PhPre P st0 ℓ0 fs ℓ (st.set 75 v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨ectx_set P hP h1 75 (by decide) (by decide) v hv, fun i hi => ?_, h3, h4,
    (set_w_ne st 75 70 v (by decide)).trans h5, (set_w_ne st 75 71 v (by decide)).trans h6,
    (set_w_ne st 75 72 v (by decide)).trans h7, h8, h9⟩
  have : i ≠ 75 := by intro e; subst e; unfold KD at hi; simp at hi
  rw [set_w_ne _ _ _ _ this]; exact h2 i hi
theorem dispatch_reach (hP : EHyp P) (hst : HStepE P) (hin : HInE P) (b : Bool) (p : ℕ) (hp : p < 3)
    (st0 : St) (ℓ0 : ℕ) (fs : List ℕ) (ℓ : ℕ) (st : St) (h : PhPre P st0 ℓ0 fs ℓ st)
    (h74 : st.w 74 = frameC b p) :
    DReach P.x P.W P.S (dispatch P.ds b) st
      (IterPost P st0 ℓ0 fs ℓ (frameC b p) st.dirty)
      (P.stepBound + (if ℓ = 1 ∧ p < 2 then P.stepBound else 0) + 10 * P.stepC) := by
  have hop := opC_le P
  have hct := ctlC_le P
  have hdl := hdl P hP
  have hfl : frameC b p < 8 := by cases b <;> simp [frameC] <;> omega
  have hpre : ∀ v, v < 2 ^ P.W → PhPre P st0 ℓ0 fs ℓ (st.set 75 v) :=
    fun v hv => PhPre.set75 P hP h v hv
  unfold dispatch
  simp only [seqs]
  refine DReach.mono (B := opCost P.W P.S + (ctlCost + (opCost P.W P.S + (ctlCost +
      (P.stepBound + (if ℓ = 1 ∧ p < 2 then P.stepBound else 0) +
        6 * P.stepC))))) ?_ (fun s hs => hs) (by omega)
  refine DReach.opSeq trivial ?_
  simp only [Op.apply, h74]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · refine DReach.mono (DReach.iteF (by cases b <;> simp [frameC, set_w_eq])
      (DReach.opSeq trivial (DReach.iteF ?_ (phase01_reach P hP hst hin b 0 (by omega) st0 ℓ0 fs ℓ _
        (PhPre.set75 P hP (hpre (frameC b 0) (by omega)) ((st.set 75 (frameC b 0)).w 75 / 2)
          (by rw [set_w_eq]; omega)))))) (fun s hs => hs) ?_
    · cases b <;> simp [frameC, Op.apply, set_w_eq]
    · split_ifs <;> simp_all <;> omega
  · refine DReach.mono (DReach.iteT (by cases b <;> simp [frameC, set_w_eq])
      (phase01_reach P hP hst hin b 1 (by omega) st0 ℓ0 fs ℓ _ (hpre _ (by omega))))
      (fun s hs => hs) ?_
    · split_ifs <;> simp_all <;> omega
  · refine DReach.mono (DReach.iteF (by cases b <;> simp [frameC, set_w_eq])
      (DReach.opSeq trivial (DReach.iteT ?_ (phase2_reach P hP hst b st0 ℓ0 fs ℓ _
        (PhPre.set75 P hP (hpre (frameC b 2) (by omega)) ((st.set 75 (frameC b 2)).w 75 / 2)
          (by rw [set_w_eq]; omega)))))) (fun s hs => hs) ?_
    · cases b <;> simp [frameC, Op.apply, set_w_eq]
    · simp; omega
end
end EVF
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494S
namespace EV
namespace EVF
open CatalyticSorting494.Sorting
section
variable (P : EP)
def preState (W : ℕ) (x : List Bool) (st : St) : St :=
  Op.apply x W (Op.apply x W (Op.apply x W (Op.apply x W (Op.apply x W
    (Op.apply x W st (.pop 74)) (.copy 71 70)) (.dec 71)) (.copy 75 74)) (.shr 75 75)) (.shr 75 75)
theorem preState_facts (W : ℕ) (x : List Bool) (st : St) (fs : List ℕ) (f : ℕ)
    (hs : st.stk = fs ++ [f]) :
    let s := preState W x st
    s.stk = fs ∧ s.dirty = st.dirty ∧ s.w 74 = f ∧ s.w 75 = f / 2 / 2 ∧
      s.w 71 = (st.w 70 + (2 ^ W - 1)) % 2 ^ W ∧ s.ia = st.ia ∧ s.da = st.da ∧
      (∀ i : Wd, i ≠ 71 → i ≠ 74 → i ≠ 75 → s.w i = st.w i) := by
  simp only [preState, Op.apply, St.set, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h71 h74 h75 => ?_⟩ <;>
    simp [Function.update_apply, *]
theorem frame_decomp (f : ℕ) (hf : FrameOK f) : f = frameC (decide (4 ≤ f)) (f % 4) := by
  obtain ⟨h1, h2⟩ := hf
  by_cases h : 4 ≤ f <;> simp [frameC, h] <;> omega
structure InvL (st0 : St) (ℓ0 : ℕ) (bwd : Bool) (D0 : List Bool) (st : St) : Prop where
  ctx : ECtx P st
  kp : ∀ i, KD i → st.w i = st0.w i
  frames : ∀ f ∈ st.stk, FrameOK f
  len : st.stk.length ≤ ℓ0
  w72 : st.w 72 = st.stk.length
  w70 : st.stk ≠ [] → st.w 70 + st.stk.length = ℓ0 + 1
  w75 : st.w 75 = if st.stk = [] then 0 else 1
  pnd : P.cong (pend P.C P.iv ℓ0 st.stk (P.dec st.dirty)) (mcook P.C P.iv ℓ0 bwd (P.dec D0))
  rf : P.frame D0 st.dirty
def uC : ℕ := P.stepBound + 20 * P.stepC
theorem newFrames_ok (ℓ f : ℕ) (hf : FrameOK f) : ∀ g ∈ newFrames ℓ f, FrameOK g := by
  obtain ⟨h1, h2⟩ := hf
  intro g hg
  unfold newFrames at hg
  split_ifs at hg <;> simp at hg <;> rcases hg with rfl | rfl <;> simp [FrameOK] <;> omega
theorem newFrames_len (ℓ f : ℕ) (hl : 1 ≤ ℓ) : (newFrames ℓ f).length ≤ ℓ := by
  unfold newFrames; split_ifs <;> simp <;> omega
theorem body_reach (hP : EHyp P) (hst : HStepE P) (hin : HInE P) (st0 : St) (ℓ0 : ℕ)
    (bwd : Bool) (D0 : List Bool) (hd0 : ℓ0 ≤ P.C.depth) (st : St)
    (hI : InvL P st0 ℓ0 bwd D0 st) (hb : st.w 75 % 2 = 1) :
    ∃ st' c, Run P.x P.W P.S (loopBody P.ds) st st' c ∧ InvL P st0 ℓ0 bwd D0 st' ∧
      work P.stepBound (uC P) ℓ0 st'.stk + c + ctlCost ≤ work P.stepBound (uC P) ℓ0 st.stk := by
  have hop := opC_le P
  have hct := ctlC_le P
  have hdl := hdl P hP
  have hne : st.stk ≠ [] := by
    intro e; have := hI.w75; rw [if_pos e] at this; omega
  set fs := st.stk.dropLast with hfs
  set f := st.stk.getLast hne with hf
  have hsplit : st.stk = fs ++ [f] := (List.dropLast_append_getLast hne).symm
  have hfok : FrameOK f := hI.frames f (List.getLast_mem hne)
  have hlen := hI.len
  have h70 := hI.w70 hne
  rw [hsplit] at hlen h70
  simp only [List.length_append, List.length_singleton] at hlen h70
  set ℓ := ℓ0 - fs.length with hℓ
  have hl1 : 1 ≤ ℓ := by omega
  have e70 : st.w 70 = ℓ := by omega
  obtain ⟨p6stk, p6d, p674, p675, p671, p6ia, p6da, p6w⟩ :=
    preState_facts P.W P.x st fs f hsplit
  set s6 := preState P.W P.x st with hs6
  have hPh : PhPre P st0 ℓ0 fs ℓ s6 :=
    { ctx := ectx_of P hP hI.ctx (fun i hi => p6w i
          (by intro e; subst e; unfold EW at hi; simp at hi)
          (by intro e; subst e; unfold EW at hi; simp at hi)
          (by intro e; subst e; unfold EW at hi; simp at hi))
        (fun i => by
          by_cases e71 : i = 71
          · subst e71; rw [p671]; exact Nat.mod_lt _ (by omega)
          by_cases e74 : i = 74
          · subst e74; rw [p674]; have := hfok.2; omega
          by_cases e75 : i = 75
          · subst e75; rw [p675]; have := hfok.2; omega
          rw [p6w i e71 e74 e75]; exact hI.ctx.bound i) (by rw [p6d])
      kp := fun i hi => (p6w i (by intro e; subst e; unfold KD at hi; simp at hi)
          (by intro e; subst e; unfold KD at hi; simp at hi)
          (by intro e; subst e; unfold KD at hi; simp at hi)).trans (hI.kp i hi)
      hd := hd0
      stk := p6stk
      w70 := (p6w 70 (by decide) (by decide) (by decide)).trans e70
      w71 := by rw [p671, e70, show ℓ + (2 ^ P.W - 1) = (ℓ - 1) + 2 ^ P.W by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      w72 := by rw [p6w 72 (by decide) (by decide) (by decide), hI.w72, hsplit]; simp
      l1 := hl1
      lsum := by omega }
  have hfd := frame_decomp f hfok
  set b := decide (4 ≤ f)
  set p := f % 4
  have hp3 : p < 3 := hfok.1
  have hdisp := dispatch_reach P hP hst hin b p hp3 st0 ℓ0 fs ℓ s6 hPh (by rw [p674]; exact hfd)
  rw [← hfd] at hdisp
  have hpre_eq : loopBody P.ds = .seq (.op (.pop 74)) (.seq (.op (.copy 71 70)) (.seq (.op (.dec 71))
      (.seq (.op (.copy 75 74)) (.seq (.op (.shr 75 75)) (.seq (.op (.shr 75 75))
        (.seq (.ite 75 (dispatch P.ds true) (dispatch P.ds false)) (.op (.nez 75 72)))))))) := rfl
  have hR : DReach P.x P.W P.S (loopBody P.ds) st
      (fun s' => InvL P st0 ℓ0 bwd D0 s' ∧ s'.stk = fs ++ newFrames ℓ f)
      (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S +
        (opCost P.W P.S + (opCost P.W P.S + ((P.stepBound +
          (if ℓ = 1 ∧ p < 2 then P.stepBound else 0) + 10 * P.stepC +
            ctlCost) + opCost P.W P.S))))))) := by
    rw [hpre_eq]
    refine DReach.opSeq (by simp [Op.Valid, hne]) (DReach.opSeq trivial (DReach.opSeq trivial
      (DReach.opSeq trivial (DReach.opSeq trivial (DReach.opSeq trivial ?_)))))
    refine DReach.seq (Q1 := IterPost P st0 ℓ0 fs ℓ f s6.dirty) ?_
      (fun s7 h7 => DReach.op trivial ?_)
    · have hb75 : s6.w 75 % 2 = if b then 1 else 0 := by
        rw [p675]; rw [hfd]; cases hb' : b <;> simp [frameC] <;> omega
      cases hbb : b
      · rw [hbb] at hdisp
        exact DReach.iteF (by change s6.w 75 % 2 = 0; rw [hb75, hbb]; rfl) hdisp
      · rw [hbb] at hdisp
        exact DReach.iteT (by change s6.w 75 % 2 = 1; rw [hb75, hbb]; rfl) hdisp
    · obtain ⟨hc7, hk7, h7stk, h772, h770, h7dec, h7rf⟩ := h7
      have hlen' : (fs ++ newFrames ℓ f).length ≤ ℓ0 := by
        simp only [List.length_append]
        have := newFrames_len ℓ f hl1; omega
      simp only [Op.apply]
      refine ⟨⟨ectx_set P hP hc7 75 (by decide) (by decide) _ (by split_ifs <;> omega),
        fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [h7stk]⟩
      · rw [set_w_ne _ _ _ _ (by intro e; subst e; unfold KD at hi; simp at hi)]; exact hk7 i hi
      · simp only [set_stk, h7stk, List.mem_append]
        rintro g (hg | hg)
        · exact hI.frames g (by rw [hsplit]; exact List.mem_append_left _ hg)
        · exact newFrames_ok ℓ f hfok g hg
      · simp only [set_stk, h7stk]; exact hlen'
      · rw [set_w_ne _ _ _ _ (by decide)]; simpa [h7stk] using h772
      · intro _; rw [set_w_ne _ _ _ _ (by decide)]; simpa [h7stk] using h770
      · rw [set_w_eq, set_stk, h772, h7stk]
        by_cases e : fs ++ newFrames ℓ f = []
        · rw [e]; rfl
        · rw [if_neg e, if_neg (fun h => e (List.eq_nil_of_length_eq_zero h))]
      · simp only [set_stk, set_dirty, h7stk]
        have hpc := pend_cong P.C P.iv P.W P.κ (dvdOK P hP) (fs ++ newFrames ℓ f) ℓ0 hlen' hd0 h7dec
        rw [pend_step P.C P.iv ℓ0 fs f ℓ hfok hℓ.symm hl1, ← hsplit, p6d] at hpc
        exact congT P hpc hI.pnd
      · simp only [set_dirty]; rw [p6d] at h7rf; exact frameT P hI.rf h7rf
  obtain ⟨st', c, hr, ⟨hI', hstk'⟩, hc⟩ := hR
  refine ⟨st', c, hr, hI', ?_⟩
  have hws := work_step P.stepBound (uC P) ℓ0 fs f ℓ hfok hℓ.symm hl1
  rw [hstk', hsplit]
  have hit : iterC P.stepBound (uC P) ℓ f =
      uC P + (if ℓ = 1 ∧ p < 2 then P.stepBound else 0) := rfl
  rw [hit] at hws
  unfold uC at hws ⊢
  split_ifs at hc hws <;> omega
theorem setc1_eq (x : List Bool) (W : ℕ) (hW : 1 < 2 ^ W) (st : St) (d : Wd) (hd : d ≠ 111) :
    Op.apply x W (Op.apply x W (Op.apply x W st (.zero d)) (.copy 111 111)) (.inc d) =
      st.set d 1 := by
  cases st
  simp only [Op.apply, St.set, St.mk.injEq, and_true]
  funext i
  simp only [Function.update_apply]
  by_cases h1 : i = d
  · subst h1; simp [hd, Nat.mod_eq_of_lt hW]
  · by_cases h2 : i = 111
    · subst h2; simp [h1, Ne.symm hd]
    · simp [h1, h2]
theorem setc1_reach (st : St) (hW : 1 < 2 ^ P.W) :
    DReach P.x P.W P.S (setc 72 1) st (fun s => s = st.set 72 1)
      (opCost P.W P.S + (opCost P.W P.S + opCost P.W P.S)) := by
  show DReach _ _ _ (.seq (.op (.zero 72)) (.seq (.op (.copy 111 111)) (.op (.inc 72)))) _ _ _
  refine DReach.opSeq trivial (DReach.opSeq trivial (DReach.op trivial ?_))
  exact setc1_eq P.x P.W hW st 72 (by decide)
theorem runA_spec_of (hP : EHyp P) (hst : HStepE P) (hin : HInE P) (bwd : Bool) :
    Spec P.x P.W P.S (runA P.ds bwd)
      (fun st => ECtx P st ∧ st.w 73 ≤ P.C.depth ∧ st.stk = [])
      (fun st st' => P.cong (P.dec st'.dirty) (mcook P.C P.iv (st.w 73) bwd (P.dec st.dirty)) ∧
        P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ st'.stk = [] ∧ Keep KD st st')
      (fun st => 2 ^ (st.w 73 + 2) * (P.stepBound + 100 * P.stepC)) := by
  intro st ⟨hc, hd, hstk⟩
  have hop := opC_le P
  have hct := ctlC_le P
  have hdl := hdl P hP
  have hS := hP.depth_S
  set ℓ0 := st.w 73 with hℓ0
  set sb := P.stepBound
  set sc := P.stepC
  have hP1 : 1 ≤ 2 ^ ℓ0 := Nat.one_le_two_pow
  have hP4 : 2 ^ (ℓ0 + 2) = 4 * 2 ^ ℓ0 := by rw [pow_add]; ring
  unfold runA
  simp only [seqs]
  by_cases h0 : ℓ0 = 0
  · refine DReach.mono (B := opCost P.W P.S + (sb + ctlCost))
      (DReach.opSeq trivial (DReach.iteT ?_ (DReach.of_spec (hin (!bwd))
        (ectx_set P hP hc 75 (by decide) (by decide) _ (by split_ifs <;> omega))
        (fun s hs => hs) le_rfl)))
      (fun s hs => ?_) ?_
    · simp [Op.apply, set_w_eq, ← hℓ0, h0]
    · obtain ⟨hd1, hrf, hcs, hk, hstk'⟩ := hs
      refine ⟨?_, hrf, hcs, by rw [hstk']; exact hstk, fun i hi => ?_⟩
      · have h0' : st.w 73 = 0 := h0
        rw [h0']
        refine congT P hd1 ?_
        cases bwd <;> simp [mcook, sg] <;> exact congR P _
      · rw [hk i (by unfold KD at hi; omega)]
        exact set_w_ne _ _ _ _ (by intro e; subst e; unfold KD at hi; simp at hi)
    · rw [hP4]; nlinarith
  · have hfr : FrameOK (frameC bwd 0) := frameC_ok bwd 0 (by omega)
    have hwi : work sb (uC P) ℓ0 [frameC bwd 0] = Fz sb (uC P) ℓ0 := by
      cases bwd <;> simp [work, Gf, frameC]
    have hmain : DReach P.x P.W P.S
        (.seq (.op (.eqz 75 73)) (.ite 75 (stepInProg P.ds (!bwd))
          (.seq (.op (.copy 70 73)) (.seq (.op (.push (frameC bwd 0))) (.seq (setc 72 1)
            (.seq (.op (.nez 75 72)) (.loop 75 (loopBody P.ds)))))))) st
        (fun s => InvL P st ℓ0 bwd st.dirty s ∧ s.w 75 % 2 = 0)
        (opCost P.W P.S + ((opCost P.W P.S + (opCost P.W P.S +
          ((opCost P.W P.S + (opCost P.W P.S + opCost P.W P.S)) +
            (opCost P.W P.S + (Fz sb (uC P) ℓ0 + ctlCost))))) + ctlCost)) := by
      refine DReach.opSeq (by exact trivial) ?_
      refine DReach.iteF (by simp [Op.apply, set_w_eq, ← hℓ0, h0]) ?_
      refine DReach.opSeq (by exact trivial) ?_
      refine DReach.opSeq ?_ ?_
      · simp only [Op.Valid, Op.apply, set_stk, hstk, List.length_nil]
        exact ⟨by unfold frameC; split_ifs <;> omega, by omega⟩
      refine DReach.seq (setc1_reach P _ (by omega)) (fun s4 h4 => ?_)
      refine DReach.opSeq (by exact trivial) ?_
      refine DReach.mono (DReach.loop (Inv := InvL P st ℓ0 bwd st.dirty)
        (Φ := fun s => work sb (uC P) ℓ0 s.stk)
        (fun s hs hb => body_reach P hP hst hin st ℓ0 bwd st.dirty hd s hs hb) _ ?_)
        (fun s hs => hs) ?_
      · subst h4
        simp only [Op.apply]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ectx_set P hP (ectx_set P hP (ectx_stk P hP (ectx_set P hP (ectx_set P hP hc 75
            (by decide) (by decide) _ (by split_ifs <;> omega)) 70 (by decide) (by decide) _
            ?_) _) 72 (by decide) (by decide) 1 (by omega)) 75 (by decide) (by decide) _
            (by split_ifs <;> omega)
          simp [St.set, Function.update_apply]; omega
        · intro i hi
          have h75 : i ≠ 75 := by intro e; subst e; unfold KD at hi; simp at hi
          have h70' : i ≠ 70 := by intro e; subst e; unfold KD at hi; simp at hi
          have h72' : i ≠ 72 := by intro e; subst e; unfold KD at hi; simp at hi
          simp [St.set, Function.update_apply, h75, h70', h72']
        · simp [St.set, hstk, hfr]
        · simp [St.set, hstk]; omega
        · simp [St.set, Function.update_apply, hstk]
        · intro _; simp [St.set, Function.update_apply, hstk]; exact hℓ0.symm
        · simp [St.set, Function.update_apply, hstk]
        · simp only [St.set, hstk, List.nil_append]
          simp only [pend, restF, frameC_mod bwd 0 (by omega), if_true]
          have : decide (4 ≤ frameC bwd 0) = bwd := by cases bwd <;> simp [frameC]
          rw [this]; exact congR P _
        · exact frameR P _
      · subst h4; simp only [Op.apply, set_stk, hstk, List.nil_append, hwi, le_refl]
    refine DReach.mono hmain (fun s hs => ?_) ?_
    · obtain ⟨hI, hb⟩ := hs
      have he : s.stk = [] := by
        by_contra e; have := hI.w75; rw [if_neg e] at this; omega
      have hp := hI.pnd
      rw [he] at hp
      simp only [pend] at hp
      exact ⟨hp, hI.rf, hI.ctx, he, fun i hi => hI.kp i hi⟩
    · have hF := Fz_le sb (uC P) ℓ0
      unfold uC at hF ⊢
      rw [hP4]
      nlinarith
end
end EVF
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
def KeepDrv (i : Wd) : Prop :=
  i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 70) ∨ i.val = 73 ∨ i.val = 107
theorem runA_spec (h : EHyp P) (hst : HStepE P) (hin : HInE P) (bwd : Bool) :
    Spec P.x P.W P.S (runA P.ds bwd)
      (fun st => ECtx P st ∧ st.w 73 ≤ P.C.depth ∧ st.stk = [])
      (fun st st' => P.cong (P.dec st'.dirty) (mcook P.C P.iv (st.w 73) bwd (P.dec st.dirty)) ∧
        P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ st'.stk = [] ∧ Keep KeepDrv st st')
      (fun st => 2 ^ (st.w 73 + 2) * (P.stepBound + 100 * P.stepC)) :=
  EVF.runA_spec_of P h hst hin bwd
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S.EVG
open CS494S CS494S.EV CS494S.EVA
section
variable {x : List Bool} {W S : ℕ}
structure SFr (W : ℕ) (st0 s : St) : Prop where
  keep : ∀ i : Wd, i.val < 64 → s.w i = st0.w i
  dirty : s.dirty = st0.dirty
  stk : s.stk = st0.stk
  bnd : ∀ i, s.w i < 2 ^ W
theorem SFr.set1 {st0 s : St} (h : SFr W st0 s) (hW : 1 ≤ W) (o : Op) (d : Wd) (hd : 64 ≤ d.val)
    (ho : okBnd o = true) (v : ℕ) (e : o.apply x W s = s.set d v) :
    SFr W st0 (o.apply x W s) := by
  refine ⟨fun i hi => ?_, ?_, ?_, bnd_apply hW o ho s h.bnd⟩
  · have : i ≠ d := ne_of_val (by omega)
    rw [e]; simp [this, h.keep i hi]
  · rw [e]; exact h.dirty
  · rw [e]; exact h.stk
theorem SFr.mac {st0 s s' : St} (h : SFr W st0 s) (d : Wd) (hd : 64 ≤ d.val)
    (hk : ∀ i : Wd, i ≠ d → i.val < 108 → s'.w i = s.w i) (hdi : s'.dirty = s.dirty)
    (hs : s'.stk = s.stk) (hb : ∀ i, s'.w i < 2 ^ W) : SFr W st0 s' :=
  ⟨fun i hi => by rw [hk i (ne_of_val (by omega)) (by omega)]; exact h.keep i hi,
    hdi.trans h.dirty, hs.trans h.stk, hb⟩
theorem nez_shr (W m : ℕ) :
    (if (2 ^ W - 1) >>> m = 0 then 0 else 1 : ℕ) = if m < W then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ m := by positivity
  by_cases hm : m < W
  · have : 2 ^ m < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hm
    have : 0 < (2 ^ W - 1) / 2 ^ m := Nat.div_pos (by omega) hp
    simp [hm]; omega
  · have : 2 ^ W ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]; simp [hm]
theorem pow_lt_iff_clog (k n : ℕ) : 2 ^ k < n ↔ k < Nat.clog 2 n :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).symm
structure L1I (W WB : ℕ) (st0 s : St) : Prop where
  fr : SFr W st0 s
  w68 : s.w 68 = 2 ^ W - 1
  w107 : s.w 107 = 1
  k_le : s.w 64 ≤ WB
  w69 : s.w 69 = 2 ^ s.w 64
  w92 : s.w 92 = if s.w 64 < WB then 1 else 0
structure L2I (W WB KB : ℕ) (st0 s : St) : Prop where
  fr : SFr W st0 s
  w68 : s.w 68 = 2 ^ W - 1
  w107 : s.w 107 = 1
  w64 : s.w 64 = WB
  w69 : s.w 69 = 2 ^ WB
  k_le : s.w 65 ≤ KB
  w99 : s.w 99 = 2 ^ s.w 65
  w92 : s.w 92 = if s.w 65 < KB then 1 else 0
theorem loop1_body {st0 : St} {WB : ℕ} (hW : 1 ≤ W) (hWBc : WB = Nat.clog 2 W)
    (hWB2 : 2 ^ WB < 2 ^ W) (hsp : st0.w 20 + 3 * W ≤ st0.dirty.length)
    (hlt : st0.dirty.length < 2 ^ W) (hWB3 : 2 ^ WB < 2 * W)
    (s : St) (hs : L1I W WB st0 s) (hc : s.w 92 % 2 = 1) :
    Fw x W S (seqs [.op (.add 69 69 69), .op (.inc 64), shrV 99 68 69, .op (.nez 92 99)]) s
      (fun s' => L1I W WB st0 s' ∧ WB - s'.w 64 < WB - s.w 64)
      (opCost W S + (opCost W S + (16 * opCost W S + opCost W S))) := by
  have hk : s.w 64 < WB := by
    rw [hs.w92] at hc; split_ifs at hc with h <;> simp_all
  have hp1 : 2 ^ (s.w 64 + 1) < 2 ^ W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hWB2
  have hp2 : 2 ^ (s.w 64 + 1) ≤ 2 ^ WB := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk1 : s.w 64 + 1 < 2 ^ W := (Nat.lt_two_pow_self).trans hp1
  have hm2 : (2 ^ s.w 64 + 2 ^ s.w 64) % 2 ^ W = 2 ^ (s.w 64 + 1) := by
    rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hp1; omega), pow_succ]; ring
  refine fw_seq (fw_op' (.add 69 69 69) rfl s) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.inc 64) rfl _) ?_
  rintro _ rfl
  have f1 := hs.fr.set1 (x := x) hW (.add 69 69 69) 69 (by decide) rfl _ rfl
  have f2 := f1.set1 (x := x) hW (.inc 64) 64 (by decide) rfl _ rfl
  set s2 := Op.apply x W (Op.apply x W s (.add 69 69 69)) (.inc 64) with hs2
  have e20 : s2.w 20 = st0.w 20 := f2.keep 20 (by decide)
  have e69 : s2.w 69 = 2 ^ (s.w 64 + 1) := by simp [hs2, Op.apply, hs.w69, hm2]
  have e64 : s2.w 64 = s.w 64 + 1 := by simp [hs2, Op.apply, Nat.mod_eq_of_lt hk1]
  refine fw_seq (fw_spec (shrV_ok x W S 99 68 69 (by decide) (by decide) (by decide))
    ⟨f2.bnd, by rw [e20, e69, f2.dirty]; omega, by rw [f2.dirty]; exact hlt⟩) ?_
  rintro s3 ⟨h3v, h3k, h3d, _, h3s, h3b⟩
  have f3 := f2.mac 99 (by decide) h3k h3d h3s h3b
  refine fw_op (.nez 92 99) rfl ⟨⟨f3.set1 (x := x) hW (.nez 92 99) 92 (by decide) rfl _ rfl, ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩
  · simp [Op.apply, h3k 68 (by decide) (by decide), hs2, hs.w68]
  · simp [Op.apply, h3k 107 (by decide) (by decide), hs2, hs.w107]
  · simp [Op.apply, h3k 64 (by decide) (by decide), e64]; omega
  · simp [Op.apply, h3k 64 (by decide) (by decide), h3k 69 (by decide) (by decide), e64, e69]
  · have : s2.w 68 = 2 ^ W - 1 := by simp [hs2, Op.apply, hs.w68]
    simp only [Op.apply, set_w, if_pos rfl, show (64 : Wd) ≠ 92 by decide, if_false, if_true]
    rw [h3v, h3k 64 (by decide) (by decide), e64, e69, this, nez_shr, hWBc]
    simp only [pow_lt_iff_clog]
  · simp [Op.apply, h3k 64 (by decide) (by decide), e64]; omega
theorem loop2_body {st0 : St} {WB KB κ : ℕ} (hW : 1 ≤ W) (hKBc : KB = Nat.clog 2 κ)
    (hKB2 : 2 ^ KB < 2 ^ W) (h19 : st0.w 19 = κ)
    (s : St) (hs : L2I W WB KB st0 s) (hc : s.w 92 % 2 = 1) :
    Fw x W S (seqs [.op (.add 99 99 99), .op (.inc 65), .op (.lt 92 99 19)]) s
      (fun s' => L2I W WB KB st0 s' ∧ KB - s'.w 65 < KB - s.w 65) (3 * opCost W S) := by
  have hk : s.w 65 < KB := by
    rw [hs.w92] at hc; split_ifs at hc with h <;> simp_all
  have hp1 : 2 ^ (s.w 65 + 1) < 2 ^ W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hKB2
  have hk1 : s.w 65 + 1 < 2 ^ W := (Nat.lt_two_pow_self).trans hp1
  have hm2 : (2 ^ s.w 65 + 2 ^ s.w 65) % 2 ^ W = 2 ^ (s.w 65 + 1) := by
    rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hp1; omega), pow_succ]; ring
  refine fw_mono (fw_ops [.add 99 99 99, .inc 65, .lt 92 99 19] rfl (by simp) s) ?_ (by simp)
  rintro _ rfl
  have f := ((hs.fr.set1 (x := x) hW (.add 99 99 99) 99 (by decide) rfl _ rfl).set1 (x := x) hW (.inc 65) 65
    (by decide) rfl _ rfl).set1 (x := x) hW (.lt 92 99 19) 92 (by decide) rfl _ rfl
  have k19 : s.w 19 = κ := by rw [hs.fr.keep 19 (by decide), h19]
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [applyAll, Op.apply, hs.w68]
  · simp [applyAll, Op.apply, hs.w107]
  · simp [applyAll, Op.apply, hs.w64]
  · simp [applyAll, Op.apply, hs.w69]
  · simp [applyAll, Op.apply, Nat.mod_eq_of_lt hk1]; omega
  · simp [applyAll, Op.apply, Nat.mod_eq_of_lt hk1, hs.w99, hm2]
  · simp [applyAll, Op.apply, Nat.mod_eq_of_lt hk1, hs.w99, hm2, k19, hKBc, pow_lt_iff_clog]
  · simp [applyAll, Op.apply, Nat.mod_eq_of_lt hk1]; omega
end
theorem setup_cost (L WB KB u c : ℕ) (h1 : WB ≤ L + 1) (h2 : KB ≤ L + 1) :
    u + (u + (3 * u + (u + (3 * u + (16 * u + (u + ((WB + 1) * (19 * u + c) + (u + (3 * u + (u + ((KB + 1) * (3 * u + c) + (u + (u + (u + (u + (16 * u + (5 * u))))))))))))))))) ≤ 1000 * (L + 2) * (u + c) := by
  have a1 : (WB + 1) * (19 * u + c) ≤ (L + 2) * (19 * u + c) := Nat.mul_le_mul_right _ (by omega)
  have a2 : (KB + 1) * (3 * u + c) ≤ (L + 2) * (3 * u + c) := Nat.mul_le_mul_right _ (by omega)
  have a3 : u ≤ (L + 2) * u := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith
section
variable {x : List Bool} {W S : ℕ}
theorem SFr.setv {st0 s : St} (h : SFr W st0 s) (d : Wd) (hd : 64 ≤ d.val) (v : ℕ)
    (hv : v < 2 ^ W) : SFr W st0 (s.set d v) := by
  refine ⟨fun i hi => ?_, h.dirty, h.stk, fun i => ?_⟩
  · have : i ≠ d := ne_of_val (by omega)
    simp [this, h.keep i hi]
  · by_cases e : i = d
    · subst e; simpa using hv
    · simp [e, h.bnd i]
end
theorem evSetup_ok (P : EP) (h : EHyp P) :
    Spec P.x P.W P.S evSetup
      (fun st => P.Inv st ∧ (∀ i, st.w i < 2 ^ P.W) ∧ st.dirty.length = P.len ∧
        st.w 16 = P.C.depth ∧ st.w 17 = P.LS ∧ st.w 18 = P.HP ∧ st.w 19 = P.κ ∧
        st.w 20 = P.base)
      (fun st st' => ECtx P st' ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk ∧
        Keep (fun i => i.val < 40) st st')
      (fun _ => 1000 * (Nat.log 2 P.W + 2) * P.stepC) := by
  rintro st ⟨hI, hb, hlen, h16, h17, h18, h19, h20⟩
  have hsp := h.space
  have hll := h.len_lt
  have hκ := h.κ_le
  unfold evalSpace at hsp
  have hW1 : 1 ≤ P.W := by omega
  have hWB3 : 2 ^ P.WB < 2 * P.W := pow_WB_lt hW1
  have h2W : 2 * P.W ≤ 2 ^ P.W := two_mul_le_pow hW1
  have hKB3 : 2 ^ P.KB < 2 * P.κ := pow_WB_lt hκ.1
  have hWBle : P.WB ≤ Nat.log 2 P.W + 1 := clog_le_log
  have hKBle : P.KB ≤ P.WB := Nat.clog_mono_right 2 hκ.2
  have hWB2 : 2 ^ P.WB < 2 ^ P.W := by omega
  have hKB2 : 2 ^ P.KB < 2 ^ P.W := by omega
  have hWBW : P.WB < P.W := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hWB2
  have hM1 : 1 < 2 ^ P.W := Nat.one_lt_two_pow (by omega)
  have hsp3 : st.w 20 + 3 * P.W ≤ st.dirty.length := by omega
  have hlt : st.dirty.length < 2 ^ P.W := by omega
  refine fw_mono (c := opCost P.W P.S + (opCost P.W P.S + (3 * opCost P.W P.S + (opCost P.W P.S + (3 * opCost P.W P.S + (16 * opCost P.W P.S + (opCost P.W P.S + ((P.WB + 1) * (19 * opCost P.W P.S + ctlCost) + (opCost P.W P.S + (3 * opCost P.W P.S + (opCost P.W P.S + ((P.KB + 1) * (3 * opCost P.W P.S + ctlCost) + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (16 * opCost P.W P.S + (5 * opCost P.W P.S)))))))))))))))))) ?_ (fun _ h => h)
    (by unfold EP.stepC; exact setup_cost _ _ _ _ _ hWBle (by omega))
  have f0 : SFr P.W st st := ⟨fun _ _ => rfl, rfl, rfl, hb⟩
  refine fw_seq (fw_op' (.zero 68) rfl st) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.dec 68) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_setc1 107 (by decide) hW1) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.zero 64) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_setc1 69 (by decide) hW1) ?_
  rintro _ rfl
  have f1 := (((f0.set1 (x := P.x) hW1 (.zero 68) 68 (by decide) rfl _ rfl).set1 (x := P.x) hW1
    (.dec 68) 68 (by decide) rfl _ rfl).setv 107 (by decide) 1 hM1).set1 (x := P.x) hW1
    (.zero 64) 64 (by decide) rfl _ rfl |>.setv 69 (by decide) 1 hM1
  set s1 := (Op.apply P.x P.W ((Op.apply P.x P.W (Op.apply P.x P.W st (.zero 68)) (.dec 68)).set
    107 1) (.zero 64)).set 69 1 with hs1
  have g20 : s1.w 20 = st.w 20 := f1.keep 20 (by decide)
  have g68 : s1.w 68 = 2 ^ P.W - 1 := by simp [hs1, Op.apply]
  refine fw_seq (fw_spec (shrV_ok P.x P.W P.S 99 68 69 (by decide) (by decide) (by decide))
    ⟨f1.bnd, by rw [g20, f1.dirty]; simp [hs1]; omega, by rw [f1.dirty]; exact hlt⟩) ?_
  rintro s2 ⟨h2v, h2k, h2d, _, h2s, h2b⟩
  have f2 := f1.mac 99 (by decide) h2k h2d h2s h2b
  refine fw_seq (fw_op' (.nez 92 99) rfl s2) ?_
  rintro _ rfl
  have hL1 : L1I P.W P.WB st (Op.apply P.x P.W s2 (.nez 92 99)) := by
    refine ⟨f2.set1 (x := P.x) hW1 (.nez 92 99) 92 (by decide) rfl _ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Op.apply, h2k 68 (by decide) (by decide), g68]
    · simp [Op.apply, h2k 107 (by decide) (by decide), hs1]
    · simp [Op.apply, h2k 64 (by decide) (by decide), hs1]
    · simp [Op.apply, h2k 64 (by decide) (by decide), h2k 69 (by decide) (by decide), hs1]
    · have e69 : s1.w 69 = 2 ^ 0 := by simp [hs1]
      simp only [Op.apply, set_w, if_pos rfl, show (64 : Wd) ≠ 92 by decide, if_false, if_true]
      rw [h2v, h2k 64 (by decide) (by decide), e69, g68, nez_shr]
      have : s1.w 64 = 0 := by simp [hs1, Op.apply]
      rw [this]; unfold EP.WB; simp only [pow_lt_iff_clog]
  refine fw_seq (fw_mono (fw_loop (L1I P.W P.WB st) (fun s' => P.WB - s'.w 64)
    (opCost P.W P.S + (opCost P.W P.S + (16 * opCost P.W P.S + opCost P.W P.S))) hL1
    (fun s' hs' hc' => loop1_body hW1 rfl hWB2 hsp3 hlt hWB3 s' hs' hc'))
    (fun _ h => h) (by
      refine Nat.mul_le_mul (by omega) (le_of_eq (by ring)))) ?_
  rintro s3 ⟨hL3, hc3⟩
  have k3 : s3.w 64 = P.WB := by
    have := hL3.k_le
    rw [hL3.w92] at hc3; split_ifs at hc3 with hh <;> first | omega | simp at hc3
  refine fw_seq (fw_op' (.zero 65) rfl s3) ?_
  rintro _ rfl
  refine fw_seq (fw_setc1 99 (by decide) hW1) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.lt 92 99 19) rfl _) ?_
  rintro _ rfl
  have f4 := ((hL3.fr.set1 (x := P.x) hW1 (.zero 65) 65 (by decide) rfl _ rfl).setv 99
    (by decide) 1 hM1).set1 (x := P.x) hW1 (.lt 92 99 19) 92 (by decide) rfl _ rfl
  have k19 : s3.w 19 = P.κ := by rw [hL3.fr.keep 19 (by decide), h19]
  have hL4 : L2I P.W P.WB P.KB st (Op.apply P.x P.W ((Op.apply P.x P.W s3 (.zero 65)).set 99 1)
      (.lt 92 99 19)) := by
    refine ⟨f4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Op.apply, hL3.w68]
    · simp [Op.apply, hL3.w107]
    · simp [Op.apply, k3]
    · simp [Op.apply, hL3.w69, k3]
    · simp [Op.apply]
    · simp [Op.apply]
    · simp [Op.apply, k19]; unfold EP.KB; simp only [← pow_lt_iff_clog, pow_zero]
  refine fw_seq (fw_mono (fw_loop (L2I P.W P.WB P.KB st) (fun s' => P.KB - s'.w 65)
    (3 * opCost P.W P.S) hL4 (fun s' hs' hc' => loop2_body hW1 rfl hKB2 h19 s' hs' hc'))
    (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))) ?_
  rintro s5 ⟨hL5, hc5⟩
  have k5 : s5.w 65 = P.KB := by
    have := hL5.k_le
    rw [hL5.w92] at hc5; split_ifs at hc5 with hh <;> first | omega | simp at hc5
  refine fw_seq (fw_op' (.add 66 65 64) rfl s5) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.inc 66) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.inc 66) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.inc 66) rfl _) ?_
  rintro _ rfl
  have f6 := (((hL5.fr.set1 (x := P.x) hW1 (.add 66 65 64) 66 (by decide) rfl _ rfl).set1
    (x := P.x) hW1 (.inc 66) 66 (by decide) rfl _ rfl).set1 (x := P.x) hW1 (.inc 66) 66
    (by decide) rfl _ rfl).set1 (x := P.x) hW1 (.inc 66) 66 (by decide) rfl _ rfl
  set s6 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W s5
    (.add 66 65 64)) (.inc 66)) (.inc 66)) (.inc 66) with hs6
  have g6 : ∀ i : Wd, i ≠ 66 → s6.w i = s5.w i := fun i hi => by simp [hs6, Op.apply, hi]
  have g66 : s6.w 66 = P.SB := by
    have a1 : P.KB + P.WB < 2 ^ P.W := by omega
    have a2 : P.KB + P.WB + 1 < 2 ^ P.W := by omega
    have a3 : P.KB + P.WB + 1 + 1 < 2 ^ P.W := by omega
    have a4 : P.KB + P.WB + 1 + 1 + 1 < 2 ^ P.W := by omega
    simp [hs6, Op.apply, k5, hL5.w64, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2,
      Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt a4]
    unfold EP.SB; omega
  have hQ : 2 ^ P.WB ≤ 2 ^ (Nat.log 2 P.W + 1) := Nat.pow_le_pow_right (by norm_num) hWBle
  have hHP : P.HP * 2 ^ P.WB ≤ 2 ^ (Nat.log 2 P.W + 1) *
      (16 * P.κ * 2 ^ P.LS * (P.C.depth + 1) + P.HP) := by
    calc P.HP * 2 ^ P.WB ≤ P.HP * 2 ^ (Nat.log 2 P.W + 1) := Nat.mul_le_mul_left _ hQ
      _ = 2 ^ (Nat.log 2 P.W + 1) * P.HP := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hR : P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + P.base < 2 ^ P.W := by
    omega
  have g18 : s6.w 18 = P.HP := by rw [f6.keep 18 (by decide), h18]
  have g20' : s6.w 20 = P.base := by rw [f6.keep 20 (by decide), h20]
  have g64 : s6.w 64 = P.WB := by rw [g6 64 (by decide), hL5.w64]
  refine fw_seq (fw_spec (shlV_ok P.x P.W P.S 67 18 64 (by decide) (by decide) (by decide))
    ⟨f6.bnd, by rw [g20', g64, f6.dirty]; omega, by rw [f6.dirty]; exact hlt⟩) ?_
  rintro s7 ⟨h7v, h7k, h7d, _, h7s, h7b⟩
  have f7 := f6.mac 67 (by decide) h7k h7d h7s h7b
  refine fw_mono (fw_ops [.add 67 67 69, .add 67 67 69, .add 67 67 69, .add 67 67 69,
    .add 67 67 20] rfl (by simp) s7) ?_ (by simp)
  rintro _ rfl
  have fF : SFr P.W st (applyAll P.x P.W [.add 67 67 69, .add 67 67 69, .add 67 67 69,
      .add 67 67 69, .add 67 67 20] s7) :=
    ⟨fun i hi => by
      have : i ≠ 67 := ne_of_val (by omega)
      simp [applyAll, Op.apply, this, f7.keep i hi], f7.dirty, f7.stk,
     bnd_applyAll hW1 _ rfl _ f7.bnd⟩
  have v67 : s7.w 67 = P.HP * 2 ^ P.WB := by
    rw [h7v, g18, g64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have k7 : ∀ i : Wd, i ≠ 67 → i.val < 108 → s7.w i = s6.w i := h7k
  have v69 : s7.w 69 = 2 ^ P.WB := by
    rw [k7 69 (by decide) (by decide), g6 69 (by decide), hL5.w69]
  have v20 : s7.w 20 = P.base := by rw [k7 20 (by decide) (by decide), g20']
  have e1 : (P.HP * 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W = P.HP * 2 ^ P.WB + 2 ^ P.WB :=
    Nat.mod_eq_of_lt (by omega)
  have e2 : (P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W =
      P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  have e3 : (P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W =
      P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  have e4 : (P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB) % 2 ^ P.W =
      P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB := Nat.mod_eq_of_lt (by omega)
  have e5 : (P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + P.base) % 2 ^ P.W =
      P.HP * 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + 2 ^ P.WB + P.base :=
    Nat.mod_eq_of_lt hR
  have kk : ∀ i : Wd, i ≠ 67 → i ≠ 66 → i.val < 108 → s7.w i = s5.w i := fun i a b c => by
    rw [k7 i a c, g6 i b]
  refine ⟨⟨h.inv_stable st _ (fun i hi => fF.keep i (by omega)) (by rw [fF.dirty]) hI,
    fF.bnd, by rw [fF.dirty, hlen], fF.keep 16 (by decide) ▸ h16, fF.keep 17 (by decide) ▸ h17,
    fF.keep 18 (by decide) ▸ h18, fF.keep 19 (by decide) ▸ h19, fF.keep 20 (by decide) ▸ h20,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fF.dirty, fF.stk, fun i hi => fF.keep i (by omega)⟩
  · simp [applyAll, Op.apply, kk 64 (by decide) (by decide) (by decide), hL5.w64]
  · simp [applyAll, Op.apply, kk 65 (by decide) (by decide) (by decide), k5]
  · simp [applyAll, Op.apply, k7 66 (by decide) (by decide), g66]
  · simp [applyAll, Op.apply, v67, v69, v20, e1, e2, e3, e4, e5]
    unfold EP.R0 EP.HB; ring
  · simp [applyAll, Op.apply, kk 68 (by decide) (by decide) (by decide), hL5.w68]
  · simp [applyAll, Op.apply, v69]
  · simp [applyAll, Op.apply, kk 107 (by decide) (by decide) (by decide), hL5.w107]
end CS494S.EVG
end

section
set_option autoImplicit false
namespace CS494S.EVG
open CS494S CS494S.EV CS494S.EVA
variable (P : EP)
def Hit (om : OutMap) (Dt : List Bool) (i p : ℕ) : Prop :=
  i < P.C.size P.C.depth ∧ om.act i = true ∧ ∃ s, om.lo i ≤ s ∧ s < om.hi i ∧
    om.a i + (s - om.lo i) = p ∧ P.dec Dt (.out P.C.depth i s) % 2 = 1
variable {P}
theorem hit_lt {om : OutMap} {y : List Bool} {Dt : List Bool} {i p : ℕ}
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base) (hh : Hit P om Dt i p) :
    p < P.base := by
  obtain ⟨hi, ha, s, h1, h2, h3, _⟩ := hh
  have := hp.out_lanes i hi ha
  have := hp.base_ge
  omega
theorem hit_unique {om : OutMap} {y : List Bool} {Dt : List Bool} {i i' p : ℕ}
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base) (hh : Hit P om Dt i p)
    (hh' : Hit P om Dt i' p) : i = i' := by
  obtain ⟨hi, ha, s, h1, h2, h3, _⟩ := hh
  obtain ⟨hi', ha', s', h1', h2', h3', _⟩ := hh'
  exact (hp.out_inj i s i' s' hi ha h1 h2 hi' ha' h1' h2' (h3.trans h3'.symm)).1
theorem planeVal_mod2 (Dt : List Bool) (a WB κ s : ℕ) (hκ : 1 ≤ κ) :
    planeVal Dt a WB κ s % 2 = (Dt.getD (a + s) false).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  unfold planeVal
  rw [Finset.sum_range_succ']
  have : ∀ j ∈ Finset.range k, (Dt.getD (a + (j + 1) * 2 ^ WB + s) false).toNat * 2 ^ (j + 1) =
      2 * ((Dt.getD (a + (j + 1) * 2 ^ WB + s) false).toNat * 2 ^ j) := fun j _ => by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  simp only [zero_mul, add_zero, pow_zero, mul_one]
  have hb : (Dt.getD (a + s) false).toNat < 2 := by cases Dt.getD (a + s) false <;> simp
  omega
theorem out_parity {om : OutMap} {y : List Bool} (h : EHyp P)
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base) (Dt : List Bool) {i s : ℕ}
    (hi : i < P.C.size P.C.depth) (ha : om.act i = true) (hs : s < om.hi i) :
    (P.dec Dt (.out P.C.depth i s) % 2 = 1) ↔ Dt.getD (P.lay.blk P.C.depth i + s) false = true := by
  have hl := hp.out_lanes i hi ha
  have hsl : s < P.C.lanes P.C.depth i := by omega
  have hlive : P.C.Live P.C.depth i s = true := by simp [VC.Live, hi, hsl]
  have hκ := h.κ_le
  have hD : P.lay.D = P.C.depth := rfl
  unfold EP.dec decodeM
  simp only [hD, le_refl, hlive, and_self, if_true]
  by_cases hv : P.C.vec P.C.depth i = true
  · simp only [hv, if_true]
    have := planeVal_mod2 Dt (P.lay.blk P.C.depth i) P.lay.WB P.lay.κ s hκ.1
    have hb : (Dt.getD (P.lay.blk P.C.depth i + s) false).toNat < 2 := by
      cases Dt.getD (P.lay.blk P.C.depth i + s) false <;> simp
    constructor
    · intro e
      have : planeVal Dt (P.lay.blk P.C.depth i) P.lay.WB P.lay.κ s % 2 = 1 := by omega
      cases hc : Dt.getD (P.lay.blk P.C.depth i + s) false <;> simp_all
    · intro e; rw [e] at this; simp at this; omega
  · simp only [hv, Bool.false_eq_true, if_false]
    have hs0 : s = 0 := by
      have : P.C.lanes P.C.depth i = 1 := by simp [VC.lanes, hv]
      omega
    subst hs0
    have hW : 1 ≤ P.lay.W := by
      show 1 ≤ P.W; omega
    have := rdBits_testBit Dt (P.lay.blk P.C.depth i) P.lay.W 0
    rw [Nat.testBit_zero] at this
    simp only [show 0 < P.lay.W by omega, decide_true, Bool.true_and, add_zero] at this
    rw [add_zero, ← this]
    simp only [decide_eq_true_eq]
    omega
theorem mask_eq (W n : ℕ) (hn : n ≤ W) :
    ((1 <<< n) % 2 ^ W + (2 ^ W - 1)) % 2 ^ W = 2 ^ n - 1 := by
  rw [Nat.one_shiftLeft]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rcases Nat.lt_or_ge n W with h | h
  · have h2 : 2 ^ n < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) h
    rw [Nat.mod_eq_of_lt h2]
    rw [show 2 ^ n + (2 ^ W - 1) = (2 ^ n - 1) + 2 ^ W by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have : n = W := by omega
    subst this
    simp
theorem xor_tape (Dt : List Bool) (a blk lo n W : ℕ) (hn : lo + n ≤ W) (hW : a + W ≤ Dt.length)
    (p : ℕ) :
    (wrBits Dt a W (rdBits Dt a W ^^^ ((rdBits Dt blk W >>> lo) &&& (2 ^ n - 1)))).getD p false =
      xor (Dt.getD p false) (decide (a ≤ p ∧ p < a + n) && Dt.getD (blk + lo + (p - a)) false) := by
  rw [wrBits_getD]
  split_ifs with h
  · rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, rdBits_testBit,
      rdBits_testBit, Nat.testBit_two_pow_sub_one]
    have e : a + (p - a) = p := by omega
    rw [e]
    have hpa : p - a < W := by omega
    by_cases h2 : p < a + n
    · simp [hpa, show p - a < n by omega, show lo + (p - a) < W by omega, h.2.1, h2,
        Nat.add_assoc]
    · simp [hpa, show ¬ p - a < n by omega, h2]
  · by_cases h3 : a ≤ p ∧ p < a + n
    · exfalso; omega
    · simp [h3]
theorem decide_or_xor (A B : Prop) [Decidable A] [Decidable B] (h : ¬ (A ∧ B)) :
    decide (A ∨ B) = xor (decide A) (decide B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all
def KO (i : Wd) : Prop := (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) ∨ i.val = 77
variable (P)
open Classical in
structure OB (om : OutMap) (st0 : St) (c : ℕ) (s : St) : Prop where
  keep : ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) → s.w i = st0.w i
  inv : P.Inv s
  bnd : ∀ i, s.w i < 2 ^ P.W
  dlen : s.dirty.length = st0.dirty.length
  stk : s.stk = st0.stk
  w77 : s.w 77 = P.C.size P.C.depth
  tape : ∀ p, s.dirty.getD p false =
    xor (st0.dirty.getD p false) (decide (∃ i, i < c ∧ Hit P om st0.dirty i p))
variable {P}
theorem OB.mono (h : EHyp P) {om : OutMap} {st0 s s' : St} {c : ℕ} (hb : OB P om st0 c s)
    (hk : ∀ i : Wd, KO i → s'.w i = s.w i) (hd : s'.dirty = s.dirty) (hs : s'.stk = s.stk)
    (hbd : ∀ i, s'.w i < 2 ^ P.W) : OB P om st0 c s' :=
  ⟨fun i hi => (hk i (Or.inl hi)).trans (hb.keep i hi),
   h.inv_stable s s' (fun i hi => hk i (Or.inl (Or.inl hi))) (by rw [hd]) hb.inv, hbd,
   by rw [hd, hb.dlen], hs.trans hb.stk, (hk 77 (Or.inr rfl)).trans hb.w77,
   fun p => by rw [hd]; exact hb.tape p⟩
theorem OB.op (h : EHyp P) {om : OutMap} {st0 s : St} {c : ℕ} (hb : OB P om st0 c s)
    (o : Op) (d : Wd) (hd : ¬ KO d) (ho : okBnd o = true) (v : ℕ) (e : o.apply P.x P.W s = s.set d v)
    (hW : 1 ≤ P.W) : OB P om st0 c (o.apply P.x P.W s) :=
  hb.mono h (fun i hi => by
      have : i ≠ d := fun e' => hd (e' ▸ hi)
      rw [e]; simp [this]) (by rw [e]; rfl) (by rw [e]; rfl) (bnd_apply hW o ho s hb.bnd)
theorem OB.mac (h : EHyp P) {om : OutMap} {st0 s s' : St} {c : ℕ} (hb : OB P om st0 c s)
    (d : Wd) (hd : ¬ KO d) (hk : ∀ i : Wd, i ≠ d → i.val < 108 → s'.w i = s.w i)
    (hdi : s'.dirty = s.dirty) (hs : s'.stk = s.stk) (hbd : ∀ i, s'.w i < 2 ^ P.W) :
    OB P om st0 c s' :=
  hb.mono h (fun i hi => hk i (fun e' => hd (e' ▸ hi)) (by unfold KO at hi; omega)) hdi hs hbd
theorem OB.da (h : EHyp P) {om : OutMap} {st0 s : St} {c : ℕ} (hb : OB P om st0 c s) (a : Wd) :
    OB P om st0 c (Op.apply P.x P.W s (.setDA a)) :=
  hb.mono h (fun _ _ => rfl) rfl rfl hb.bnd
open Classical in
theorem out_branch (h : EHyp P) {om : OutMap} {y : List Bool}
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base) {st0 : St} (he : ECtx P st0)
    (k : ℕ) (hk : k < P.C.size P.C.depth) (hact : om.act k = true)
    (s : St) (hs : OB P om st0 k s) (h76 : s.w 76 = k) (h100 : s.w 100 = om.a k)
    (h101 : s.w 101 = om.lo k) (h102 : s.w 102 = om.hi k) :
    Fw P.x P.W P.S (seqs [blkAddr 78 16 76, .op (.setDA 78), .op (.loadD 104), shrV 104 104 101,
        .op (.sub 105 102 101), setc 106 1, shlV 106 106 105, .op (.dec 106),
        .op (.band 104 104 106), .op (.setDA 100), .op (.loadD 105), .op (.bxor 105 105 104),
        .op (.storeD 105)]) s
      (fun s' => OB P om (st0) (k + 1) s' ∧ s'.w 76 = k)
      (40 * opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (16 * opCost P.W P.S +
        (opCost P.W P.S + (3 * opCost P.W P.S + (16 * opCost P.W P.S + (opCost P.W P.S +
        (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S +
        opCost P.W P.S)))))))))))) := by
  obtain ⟨hW1, -, -, -, -, hR0, -, -, -, hLS, hSB, h3W, -⟩ := lay_bounds P h
  have hll := h.len_lt
  have hW2 : P.W < 2 ^ P.W := Nat.lt_two_pow_self
  have hl := hp.out_lanes k hk hact
  have hyb := hp.base_ge
  have hlanes : P.C.lanes P.C.depth k ≤ P.W := by
    unfold VC.lanes; split_ifs <;> [rw [h.F_eq]; omega]
  have hblk := blk_lt P h P.C.depth k le_rfl hk
  have hSBW : P.W ≤ 2 ^ P.SB := by
    have := Nat.lt_two_pow_self (n := P.W)
    have : 2 ^ P.W ≤ 2 ^ P.SB ∨ P.W ≤ 2 ^ P.SB := by
      rcases Nat.lt_or_ge P.SB P.W with hh | hh
      · right
        have := (lay_bounds P h).2.1
        have : P.WB ≤ P.SB := by unfold EP.SB; omega
        calc P.W ≤ 2 ^ P.WB := (lay_bounds P h).2.1
          _ ≤ 2 ^ P.SB := Nat.pow_le_pow_right (by norm_num) this
      · left; exact Nat.pow_le_pow_right (by norm_num) hh
    omega
  have hdl : s.dirty.length = P.len := by rw [hs.dlen, he.dlen]
  have k16 : s.w 16 = P.C.depth := by rw [hs.keep 16 (by decide), he.w16]
  have k17 : s.w 17 = P.LS := by rw [hs.keep 17 (by decide), he.w17]
  have k20 : s.w 20 = P.base := by rw [hs.keep 20 (by decide), he.w20]
  have k66 : s.w 66 = P.SB := by rw [hs.keep 66 (by decide), he.w66]
  have k67 : s.w 67 = P.R0 := by rw [hs.keep 67 (by decide), he.w67]
  have eblk : P.R0 + (P.C.depth * 2 ^ P.LS + k) * 2 ^ P.SB = P.lay.blk P.C.depth k := rfl
  refine fw_seq (fw_spec (blkAddr_ok P.x P.W P.S 78 16 76 (by decide) (by decide) (by decide))
    ⟨hs.bnd, by rw [k20, k17, hdl]; omega, by rw [k20, k66, hdl]; omega, by rw [hdl]; exact hll,
      by rw [k67, k16, k17, h76, k66, eblk]; omega⟩) ?_
  rintro s1 ⟨h1v, h1k, h1d, _, h1s, h1b⟩
  rw [k67, k16, k17, h76, k66, eblk] at h1v
  have o1 := hs.mac h 78 (by unfold KO; decide) h1k h1d h1s h1b
  refine fw_seq (fw_op' (.setDA 78) rfl s1) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.loadD 104) rfl _) ?_
  rintro _ rfl
  have o2 := (o1.da h 78).op h (.loadD 104) 104 (by unfold KO; decide) rfl _ rfl hW1
  set s2 := Op.apply P.x P.W (Op.apply P.x P.W s1 (.setDA 78)) (.loadD 104) with hs2
  have g20 : s2.w 20 = P.base := by rw [o2.keep 20 (by decide), he.w20]
  have g101 : s2.w 101 = om.lo k := by
    simp [hs2, Op.apply, h1k 101 (by decide) (by decide), h101]
  have g102 : s2.w 102 = om.hi k := by
    simp [hs2, Op.apply, h1k 102 (by decide) (by decide), h102]
  have g100 : s2.w 100 = om.a k := by
    simp [hs2, Op.apply, h1k 100 (by decide) (by decide), h100]
  have g76 : s2.w 76 = k := by simp [hs2, Op.apply, h1k 76 (by decide) (by decide), h76]
  have g104 : s2.w 104 = rdBits s.dirty (P.lay.blk P.C.depth k) P.W := by
    simp [hs2, Op.apply, h1v, h1d]
  have gd : s2.dirty = s.dirty := by simp [hs2, Op.apply, h1d]
  refine fw_seq (fw_spec (shrV_ok P.x P.W P.S 104 104 101 (by decide) (by decide) (by decide))
    ⟨o2.bnd, by rw [g20, g101, gd, hdl]; omega, by rw [gd, hdl]; exact hll⟩) ?_
  rintro s3 ⟨h3v, h3k, h3d, _, h3s, h3b⟩
  have o3 := o2.mac h 104 (by unfold KO; decide) h3k h3d h3s h3b
  rw [g104, g101] at h3v
  refine fw_seq (fw_op' (.sub 105 102 101) rfl s3) ?_
  rintro _ rfl
  refine fw_seq (fw_setc1 106 (by decide) hW1) ?_
  rintro _ rfl
  set s4 := (Op.apply P.x P.W s3 (.sub 105 102 101)).set 106 1 with hs4
  have o4 : OB P om st0 k s4 :=
    (o3.op h (.sub 105 102 101) 105 (by unfold KO; decide) rfl _ rfl hW1).mono h
    (fun i hi => by
      have : i ≠ 106 := ne_of_val (by unfold KO at hi; omega)
      simp [hs4, this]) (by simp [hs4]) (by simp [hs4]) (fun i => by
        by_cases e : i = 106
        · subst e; simpa [hs4] using Nat.one_lt_two_pow (n := P.W) (by omega)
        · simp [hs4, e]; exact bnd_apply hW1 (.sub 105 102 101) rfl s3 o3.bnd i)
  have hsub : (om.hi k + (2 ^ P.W - om.lo k)) % 2 ^ P.W = om.hi k - om.lo k := by
    rw [show om.hi k + (2 ^ P.W - om.lo k) = (om.hi k - om.lo k) + 2 ^ P.W by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have g105 : s4.w 105 = om.hi k - om.lo k := by
    simp [hs4, Op.apply, h3k 102 (by decide) (by decide), h3k 101 (by decide) (by decide),
      g101, g102, hsub]
  have g106 : s4.w 106 = 1 := by simp [hs4]
  have g20' : s4.w 20 = P.base := by rw [o4.keep 20 (by decide), he.w20]
  refine fw_seq (fw_spec (shlV_ok P.x P.W P.S 106 106 105 (by decide) (by decide) (by decide))
    ⟨o4.bnd, by rw [g20', g105, o4.dlen, he.dlen]; omega, by rw [o4.dlen, he.dlen]; exact hll⟩) ?_
  rintro s5 ⟨h5v, h5k, h5d, _, h5s, h5b⟩
  have o5 := o4.mac h 106 (by unfold KO; decide) h5k h5d h5s h5b
  rw [g106, g105] at h5v
  refine fw_seq (fw_op' (.dec 106) rfl s5) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.band 104 104 106) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.setDA 100) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.loadD 105) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.bxor 105 105 104) rfl _) ?_
  rintro _ rfl
  refine fw_op (.storeD 105) rfl ?_
  have o6 := ((((o5.op h (.dec 106) 106 (by unfold KO; decide) rfl _ rfl hW1).op h
    (.band 104 104 106) 104 (by unfold KO; decide) rfl _ rfl hW1).da h 100).op h (.loadD 105) 105
    (by unfold KO; decide) rfl _ rfl hW1).op h (.bxor 105 105 104) 105 (by unfold KO; decide)
    rfl _ rfl hW1
  set s6 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
    (Op.apply P.x P.W s5 (.dec 106)) (.band 104 104 106)) (.setDA 100)) (.loadD 105))
    (.bxor 105 105 104) with hs6
  have d5 : s5.dirty = s.dirty := by rw [h5d]; simp [hs4, Op.apply, h3d, gd]
  have v104 : s5.w 104 = rdBits s.dirty (P.lay.blk P.C.depth k) P.W >>> om.lo k := by
    rw [h5k 104 (by decide) (by decide)]; simp [hs4, Op.apply, h3v]
  have v100 : s5.w 100 = om.a k := by
    rw [h5k 100 (by decide) (by decide)]; simp [hs4, Op.apply, h3k 100 (by decide) (by decide), g100]
  have v76 : s5.w 76 = k := by
    rw [h5k 76 (by decide) (by decide)]; simp [hs4, Op.apply, h3k 76 (by decide) (by decide), g76]
  have hmask := mask_eq P.W (om.hi k - om.lo k) (by omega)
  have e6 : s6.dirty = s.dirty ∧ s6.da = om.a k ∧
      s6.w 105 = rdBits s.dirty (om.a k) P.W ^^^ ((rdBits s.dirty (P.lay.blk P.C.depth k) P.W
        >>> om.lo k) &&& (2 ^ (om.hi k - om.lo k) - 1)) ∧ s6.w 76 = k := by
    simp [hs6, Op.apply, d5, v100, v104, h5v, hmask, v76]
  refine ⟨⟨o6.keep, ?_, ?_, ?_, o6.stk, o6.w77, ?_⟩, ?_⟩
  · exact h.inv_stable s6 _ (fun i _ => rfl) (by simp [Op.apply, wrBits_length]) o6.inv
  · exact o6.bnd
  · rw [show ∀ st : St, (Op.apply P.x P.W st (.storeD 105)).dirty =
      wrBits st.dirty st.da P.W (st.w 105) from fun _ => rfl, wrBits_length]
    exact o6.dlen
  · intro p
    simp only [Op.apply, e6.1, e6.2.1, e6.2.2.1]
    rw [xor_tape s.dirty (om.a k) (P.lay.blk P.C.depth k) (om.lo k) (om.hi k - om.lo k) P.W
      (by omega) (by rw [hdl]; omega) p, hs.tape p, hs.tape]
    have hnb : ¬ ∃ i, i < k ∧ Hit P om st0.dirty i (P.lay.blk P.C.depth k + om.lo k + (p - om.a k)) :=
      fun ⟨i, _, hh⟩ => by have := hit_lt hp hh; omega
    simp only [hnb, decide_false, Bool.xor_false]
    rw [Bool.xor_assoc]
    congr 1
    have hiff : (∃ i, i < k + 1 ∧ Hit P om st0.dirty i p) ↔
        (∃ i, i < k ∧ Hit P om st0.dirty i p) ∨ Hit P om st0.dirty k p := by
      constructor
      · rintro ⟨i, hi, hh⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl ⟨i, hi, hh⟩
        · exact Or.inr hh
      · rintro (⟨i, hi, hh⟩ | hh)
        · exact ⟨i, by omega, hh⟩
        · exact ⟨k, by omega, hh⟩
    have hdis : ¬ ((∃ i, i < k ∧ Hit P om st0.dirty i p) ∧ Hit P om st0.dirty k p) := by
      rintro ⟨⟨i, hi, hh⟩, hh'⟩
      have := hit_unique hp hh hh'; omega
    have hHit : Hit P om st0.dirty k p ↔ (om.a k ≤ p ∧ p < om.a k + (om.hi k - om.lo k)) ∧
        st0.dirty.getD (P.lay.blk P.C.depth k + om.lo k + (p - om.a k)) false = true := by
      constructor
      · rintro ⟨-, -, s', h1, h2, h3, h4⟩
        rw [out_parity h hp st0.dirty hk hact h2] at h4
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show P.lay.blk P.C.depth k + om.lo k + (p - om.a k) = P.lay.blk P.C.depth k + s' by
          omega]
        exact h4
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨hk, hact, om.lo k + (p - om.a k), by omega, by omega, by omega, ?_⟩
        rw [out_parity h hp st0.dirty hk hact (by omega), ← Nat.add_assoc]
        exact h3
    have hHit' : decide (Hit P om st0.dirty k p) =
        (decide (om.a k ≤ p ∧ p < om.a k + (om.hi k - om.lo k)) &&
          st0.dirty.getD (P.lay.blk P.C.depth k + om.lo k + (p - om.a k)) false) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hHit
    rw [decide_eq_decide.mpr hiff, decide_or_xor _ _ hdis, hHit']
  · simp [Op.apply, e6.2.2.2]
variable (P)
structure OI (om : OutMap) (st0 : St) (s : St) : Prop where
  ob : OB P om st0 (s.w 76) s
  k_le : s.w 76 ≤ P.C.size P.C.depth
  w92 : s.w 92 = if s.w 76 < P.C.size P.C.depth then 1 else 0
variable {P}
open Classical in
theorem OB.skip (h : EHyp P) {om : OutMap} {st0 s : St} {k : ℕ} (hb : OB P om st0 k s)
    (hact : om.act k = false) :
    OB P om st0 (k + 1) (Op.apply P.x P.W s (.copy 111 111)) := by
  have e : Op.apply P.x P.W s (.copy 111 111) = s := by
    cases s; simp [Op.apply, St.set]
  rw [e]
  refine ⟨hb.keep, hb.inv, hb.bnd, hb.dlen, hb.stk, hb.w77, fun p => ?_⟩
  rw [hb.tape p]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, hi, hh⟩; exact ⟨i, by omega, hh⟩
  · rintro ⟨i, hi, hh⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨i, hi, hh⟩
    · exact absurd hh.2.1 (by simp [hact])
theorem out_body (h : EHyp P) {om : OutMap} {y : List Bool}
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base)
    (hout : Desc P.x P.W P.S P.Inv P.ds.out (fun st => st.w 41 < P.C.size P.C.depth)
      (fun st st' => st'.w 43 = (om.act (st.w 41)).toNat ∧ st'.w 44 = om.a (st.w 41) ∧
        st'.w 45 = om.lo (st.w 41) ∧ st'.w 46 = om.hi (st.w 41)) P.cD)
    {st0 : St} (he : ECtx P st0) (s : St) (hs : OI P om st0 s) (hc : s.w 92 % 2 = 1) :
    Fw P.x P.W P.S (seqs [.op (.copy 41 76), P.ds.out,
      .op (.copy 99 43), .op (.copy 100 44), .op (.copy 101 45), .op (.copy 102 46),
      .ite 99 (seqs [blkAddr 78 16 76, .op (.setDA 78), .op (.loadD 104), shrV 104 104 101,
          .op (.sub 105 102 101), setc 106 1, shlV 106 106 105, .op (.dec 106),
          .op (.band 104 104 106), .op (.setDA 100), .op (.loadD 105), .op (.bxor 105 105 104),
          .op (.storeD 105)]) skip,
      .op (.inc 76), .op (.lt 92 76 77)]) s
      (fun s' => OI P om st0 s' ∧ P.C.size P.C.depth - s'.w 76 < P.C.size P.C.depth - s.w 76)
      (opCost P.W P.S + (P.cD + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + ((40 * opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (16 * opCost P.W P.S + (opCost P.W P.S + (3 * opCost P.W P.S + (16 * opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + opCost P.W P.S)))))))))))) + ctlCost + (opCost P.W P.S + opCost P.W P.S)))))))) := by
  obtain ⟨hW1, -, -, -, -, -, hLSW, -, -, -, -, -, -⟩ := lay_bounds P h
  have hk : s.w 76 < P.C.size P.C.depth := by
    rw [hs.w92] at hc; split_ifs at hc with hh <;> simp_all
  have hsz : P.C.size P.C.depth < 2 ^ P.W :=
    lt_of_le_of_lt (h.size_le _ le_rfl) (Nat.pow_lt_pow_right (by norm_num) hLSW)
  set k := s.w 76 with hkdef
  refine fw_seq (fw_op' (.copy 41 76) rfl s) ?_
  rintro _ rfl
  have o1 := hs.ob.op h (.copy 41 76) 41 (by unfold KO; decide) rfl _ rfl hW1
  have q41 : (Op.apply P.x P.W s (.copy 41 76)).w 41 = k := by simp [Op.apply, hkdef]
  refine fw_seq (fw_spec hout ⟨o1.inv, by beta_reduce; rw [q41]; exact hk, o1.bnd⟩) ?_
  rintro s2 ⟨⟨h43, h44, h45, h46⟩, h2k, _, h2d, h2s, h2b⟩
  rw [q41] at h43 h44 h45 h46
  have o2 := o1.mono h (fun i hi => h2k i (by unfold KO at hi; omega)) h2d h2s h2b
  have g76 : s2.w 76 = k := by
    rw [h2k 76 (by decide)]; simp [Op.apply, hkdef]
  refine fw_seq (fw_op' (.copy 99 43) rfl s2) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.copy 100 44) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.copy 101 45) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.copy 102 46) rfl _) ?_
  rintro _ rfl
  have o3 := (((o2.op h (.copy 99 43) 99 (by unfold KO; decide) rfl _ rfl hW1).op h
    (.copy 100 44) 100 (by unfold KO; decide) rfl _ rfl hW1).op h (.copy 101 45) 101
    (by unfold KO; decide) rfl _ rfl hW1).op h (.copy 102 46) 102 (by unfold KO; decide) rfl _ rfl
    hW1
  set s3 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W s2
    (.copy 99 43)) (.copy 100 44)) (.copy 101 45)) (.copy 102 46) with hs3
  have f99 : s3.w 99 = (om.act k).toNat := by simp [hs3, Op.apply, h43]
  have f100 : s3.w 100 = om.a k := by simp [hs3, Op.apply, h44]
  have f101 : s3.w 101 = om.lo k := by simp [hs3, Op.apply, h45]
  have f102 : s3.w 102 = om.hi k := by simp [hs3, Op.apply, h46]
  have f76 : s3.w 76 = k := by simp [hs3, Op.apply, g76]
  refine fw_seq (fw_ite (Q := fun s' => OB P om st0 (k + 1) s' ∧ s'.w 76 = k) ?_ ?_) ?_
  · intro h1
    have hact : om.act k = true := by
      rw [f99] at h1; cases hh : om.act k <;> simp_all
    exact out_branch h hp he k hk hact s3 o3 f76 f100 f101 f102
  · intro h0
    have hact : om.act k = false := by
      rw [f99] at h0; cases hh : om.act k <;> simp_all
    refine fw_mono (fw_op' (.copy 111 111) rfl s3) ?_ (by omega)
    rintro _ rfl
    exact ⟨o3.skip h hact, by simp [Op.apply, f76]⟩
  rintro s4 ⟨o4, h4⟩
  refine fw_seq (fw_op' (.inc 76) rfl s4) ?_
  rintro _ rfl
  refine fw_op (.lt 92 76 77) rfl ?_
  have hk1 : (k + 1) % 2 ^ P.W = k + 1 := Nat.mod_eq_of_lt (by omega)
  have o5 := (o4.op h (.inc 76) 76 (by unfold KO; decide) rfl _ rfl hW1).op h (.lt 92 76 77) 92
    (by unfold KO; decide) rfl _ rfl hW1
  have e76 : (Op.apply P.x P.W (Op.apply P.x P.W s4 (.inc 76)) (.lt 92 76 77)).w 76 = k + 1 := by
    simp [Op.apply, h4, hk1]
  refine ⟨⟨e76 ▸ o5, by rw [e76]; omega, ?_⟩, by rw [e76]; omega⟩
  rw [e76]
  have : (Op.apply P.x P.W s4 (.inc 76)).w 77 = P.C.size P.C.depth := by
    simp [Op.apply, o4.w77]
  simp [Op.apply, h4, hk1, o4.w77]
theorem size_le_E (h : EHyp P) : P.C.size P.C.depth ≤ P.E := by
  have := h.work P.C.depth le_rfl
  unfold levelWork at this
  calc P.C.size P.C.depth = ∑ i ∈ Finset.range (P.C.size P.C.depth), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by omega)
    _ ≤ P.E := this
theorem out_cost (E cD u c : ℕ) :
    u + (cD + (u + (u + (u + (E + 1) * ((u + (cD + (u + (u + (u + (u + ((40 * u + (u + (u + (16 * u + (u + (3 * u + (16 * u + (u + (u + (u + (u + (u + u)))))))))))) + c + (u + u)))))))) + c))))) ≤ 1000 * (E + 1) * (cD + (u + c)) := by
  have a3 : u ≤ (E + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have a4 : cD ≤ (E + 1) * cD := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith
open Classical in
theorem outPass_ok (h : EHyp P) (om : OutMap) (y : List Bool)
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base)
    (hout : Desc P.x P.W P.S P.Inv P.ds.out (fun st => st.w 41 < P.C.size P.C.depth)
      (fun st st' => st'.w 43 = (om.act (st.w 41)).toNat ∧ st'.w 44 = om.a (st.w 41) ∧
        st'.w 45 = om.lo (st.w 41) ∧ st'.w 46 = om.hi (st.w 41)) P.cD) :
    Spec P.x P.W P.S (outPass P.ds) (ECtx P)
      (fun st st' => ECtx P st' ∧ st'.stk = st.stk ∧
        Keep (fun i : Wd => i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) st st' ∧
        st'.dirty.length = st.dirty.length ∧
        ∀ p, st'.dirty.getD p false = xor (st.dirty.getD p false) (outPar P om st.dirty p))
      (fun _ => 1000 * (P.E + 1) * (P.cD + P.stepC)) := by
  intro st he
  obtain ⟨hW1, -, -, -, -, -, hLSW, -, -, -, -, -, -⟩ := lay_bounds P h
  have hsz : P.C.size P.C.depth < 2 ^ P.W :=
    lt_of_le_of_lt (h.size_le _ le_rfl) (Nat.pow_lt_pow_right (by norm_num) hLSW)
  have hE := size_le_E h
  refine fw_mono (c := opCost P.W P.S + (P.cD + (opCost P.W P.S + (opCost P.W P.S +
    (opCost P.W P.S + (P.E + 1) * ((opCost P.W P.S + (P.cD + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + ((40 * opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (16 * opCost P.W P.S + (opCost P.W P.S + (3 * opCost P.W P.S + (16 * opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + (opCost P.W P.S + opCost P.W P.S)))))))))))) + ctlCost + (opCost P.W P.S + opCost P.W P.S)))))))) + ctlCost)))))) ?_ (fun _ h => h)
    (by unfold EP.stepC; exact out_cost _ _ _ _)
  refine fw_seq (fw_op' (.copy 40 16) rfl st) ?_
  rintro _ rfl
  have k1 : ∀ i : Wd, i ≠ 40 → (Op.apply P.x P.W st (.copy 40 16)).w i = st.w i := fun i hi => by
    simp [Op.apply, hi]
  have i1 : P.Inv (Op.apply P.x P.W st (.copy 40 16)) :=
    h.inv_stable st _ (fun i hi => k1 i (ne_of_val (by omega))) rfl he.inv
  have b1 := bnd_apply (x := P.x) hW1 (.copy 40 16) rfl st he.bound
  have w40 : (Op.apply P.x P.W st (.copy 40 16)).w 40 = P.C.depth := by
    simp [Op.apply, he.w16]
  refine fw_seq (fw_spec h.dSize ⟨i1, by beta_reduce; rw [w40], b1⟩) ?_
  rintro s2 ⟨h43, h2k, _, h2d, h2s, h2b⟩
  rw [w40] at h43
  refine fw_seq (fw_op' (.copy 77 43) rfl s2) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.zero 76) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.lt 92 76 77) rfl _) ?_
  rintro _ rfl
  set s3 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W s2 (.copy 77 43)) (.zero 76))
    (.lt 92 76 77) with hs3
  have k3 : ∀ i : Wd, i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107 → s3.w i = st.w i :=
    fun i hi => by
      have a1 : i ≠ 77 := ne_of_val (by omega)
      have a2 : i ≠ 76 := ne_of_val (by omega)
      have a3 : i ≠ 92 := ne_of_val (by omega)
      have a4 : i ≠ 40 := ne_of_val (by omega)
      simp [hs3, Op.apply, a1, a2, a3, h2k i (by omega), a4]
  have d3 : s3.dirty = st.dirty := by simp [hs3, Op.apply, h2d]
  have w76 : s3.w 76 = 0 := by simp [hs3, Op.apply]
  have hI : OI P om st s3 := by
    refine ⟨⟨k3, h.inv_stable st _ (fun i hi => k3 i (Or.inl hi)) (by rw [d3]) he.inv,
      bnd_apply (x := P.x) hW1 _ rfl _ (bnd_apply (x := P.x) hW1 _ rfl _ (bnd_apply (x := P.x) hW1 _ rfl _ h2b)),
      by rw [d3], by simp [hs3, Op.apply, h2s], by simp [hs3, Op.apply, h43],
      fun p => by rw [d3, w76]; simp⟩, by rw [w76]; omega, ?_⟩
    simp [hs3, Op.apply, h43]
  refine fw_mono (fw_loop (OI P om st) (fun s' => P.C.size P.C.depth - s'.w 76) _ hI
    (fun s' hs' hc' => out_body h hp hout he s' hs' hc')) ?_
    (Nat.mul_le_mul_right _ (by omega))
  rintro s4 ⟨hI4, hc4⟩
  have k4 : s4.w 76 = P.C.size P.C.depth := by
    have := hI4.k_le
    rw [hI4.w92] at hc4; split_ifs at hc4 with hh <;> first | omega | simp at hc4
  have ob := hI4.ob
  refine ⟨⟨ob.inv, ob.bnd, by rw [ob.dlen, he.dlen], by rw [ob.keep 16 (by decide), he.w16],
    by rw [ob.keep 17 (by decide), he.w17], by rw [ob.keep 18 (by decide), he.w18],
    by rw [ob.keep 19 (by decide), he.w19], by rw [ob.keep 20 (by decide), he.w20],
    by rw [ob.keep 64 (by decide), he.w64], by rw [ob.keep 65 (by decide), he.w65],
    by rw [ob.keep 66 (by decide), he.w66], by rw [ob.keep 67 (by decide), he.w67],
    by rw [ob.keep 68 (by decide), he.w68], by rw [ob.keep 69 (by decide), he.w69],
    by rw [ob.keep 107 (by decide), he.w107]⟩, ob.stk, ob.keep, ob.dlen, fun p => ?_⟩
  rw [ob.tape p, k4]
  congr 1
  unfold outPar
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, -, hi, ha, s, h1, h2, h3, h4⟩
    exact ⟨i, s, hi, ha, h1, h2, h3, h4⟩
  · rintro ⟨i, s, hi, ha, h1, h2, h3, h4⟩
    exact ⟨i, hi, hi, ha, s, h1, h2, h3, h4⟩
end CS494S.EVG
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
theorem evSetup_spec (h : EHyp P) :
    Spec P.x P.W P.S evSetup
      (fun st => P.Inv st ∧ (∀ i, st.w i < 2 ^ P.W) ∧ st.dirty.length = P.len ∧
        st.w 16 = P.C.depth ∧ st.w 17 = P.LS ∧ st.w 18 = P.HP ∧ st.w 19 = P.κ ∧
        st.w 20 = P.base)
      (fun st st' => ECtx P st' ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk ∧
        Keep (fun i => i.val < 40) st st')
      (fun _ => 1000 * (Nat.log 2 P.W + 2) * P.stepC) := by
  exact CS494S.EVG.evSetup_ok P h
def KeepOut (i : Wd) : Prop := i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107
theorem outPass_spec (h : EHyp P) (om : OutMap) (y : List Bool)
    (hp : PureHyp P.W P.C P.iv om y P.hp P.LS P.HP P.κ P.base)
    (hout : Desc P.x P.W P.S P.Inv P.ds.out (fun st => st.w 41 < P.C.size P.C.depth)
      (fun st st' => st'.w 43 = (om.act (st.w 41)).toNat ∧ st'.w 44 = om.a (st.w 41) ∧
        st'.w 45 = om.lo (st.w 41) ∧ st'.w 46 = om.hi (st.w 41)) P.cD) :
    Spec P.x P.W P.S (outPass P.ds) (ECtx P)
      (fun st st' => ECtx P st' ∧ st'.stk = st.stk ∧ Keep KeepOut st st' ∧
        st'.dirty.length = st.dirty.length ∧
        ∀ p, st'.dirty.getD p false = xor (st.dirty.getD p false) (outPar P om st.dirty p))
      (fun _ => 1000 * (P.E + 1) * (P.cD + P.stepC)) := by
  exact CS494S.EVG.outPass_ok h om y hp hout
end EV
end CS494S
end


