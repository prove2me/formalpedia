-- Prove2me | solution 1 for SimpleOmega94.halving_ram_compiler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T05:01:08.852974+00:00
-- url     : https://prove2.me/submissions/f93ac370-5ce9-49c1-b7b0-5f05f9e583c3

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94
namespace HalvingRAMCompiler

/-! ## Section 1: Multi-step execution `ramRunFrom` and coin-tape lemmas -/

private def ramRunFrom {w : ℕ} (prog : RAMProgram) :
    (T : ℕ) → RAMState w → Bool → (Fin T → Bool) → RAMState w × Bool
  | 0, st, ok, _ => (st, ok)
  | T + 1, st, ok, coins =>
    let r := ramRunFrom prog T st ok (fun i => coins i.castSucc)
    let c := coins (Fin.last T)
    let r' := ramStep prog r.1 c
    (r'.1, r.2 && (r'.2 || !c))

private lemma ramRunFrom_init {w : ℕ} (prog : RAMProgram) (D : ℕ → BitVec w) :
    ∀ (T : ℕ) (coins : Fin T → Bool),
      ramRun prog D T coins = ramRunFrom prog T (RAMState.init w D) true coins
  | 0, _ => rfl
  | T + 1, coins => by
    simp only [ramRun, ramRunFrom, ramRunFrom_init prog D T]

private lemma ramRunFrom_add {w : ℕ} (prog : RAMProgram) (t₁ : ℕ) :
    ∀ (t₂ : ℕ) (st : RAMState w) (ok : Bool) (coins : Fin (t₁ + t₂) → Bool),
      ramRunFrom prog (t₁ + t₂) st ok coins =
        let r₁ := ramRunFrom prog t₁ st ok (fun i => coins (Fin.castAdd t₂ i))
        ramRunFrom prog t₂ r₁.1 r₁.2 (fun i => coins (Fin.natAdd t₁ i))
  | 0, st, ok, coins => by
    simp only [Nat.add_zero, ramRunFrom]
    congr 1
  | t₂ + 1, st, ok, coins => by
    have ih := ramRunFrom_add prog t₁ t₂ st ok (fun i => coins i.castSucc)
    change (let r := ramRunFrom prog (t₁ + t₂) st ok (fun i => coins i.castSucc)
            let c := coins (Fin.last (t₁ + t₂))
            let r' := ramStep prog r.1 c
            (r'.1, r.2 && (r'.2 || !c))) =
           (let r₁ := ramRunFrom prog t₁ st ok (fun i => coins (Fin.castAdd (t₂ + 1) i))
            let r := ramRunFrom prog t₂ r₁.1 r₁.2 (fun i => coins (Fin.natAdd t₁ i.castSucc))
            let c := coins (Fin.natAdd t₁ (Fin.last t₂))
            let r' := ramStep prog r.1 c
            (r'.1, r.2 && (r'.2 || !c)))
    rw [ih]
    have h1 : (fun i : Fin t₁ => coins (Fin.castAdd t₂ i).castSucc) =
        (fun i : Fin t₁ => coins (Fin.castAdd (t₂ + 1) i)) := by
      funext i; congr 1
    have h2 : (fun i : Fin t₂ => coins (Fin.natAdd t₁ i).castSucc) =
        (fun i : Fin t₂ => coins (Fin.natAdd t₁ i.castSucc)) := by
      funext i; congr 1
    have h3 : coins (Fin.last (t₁ + t₂)) = coins (Fin.natAdd t₁ (Fin.last t₂)) := by
      congr 1
    rw [h1, h2, h3]

private lemma ramRunFrom_succ_left {w : ℕ} (prog : RAMProgram) (t : ℕ)
    (st : RAMState w) (ok : Bool) (coins : Fin (t + 1) → Bool) :
    ramRunFrom prog (t + 1) st ok coins =
      let r₁ := ramStep prog st (coins 0)
      ramRunFrom prog t r₁.1 (ok && (r₁.2 || !(coins 0))) (fun i => coins i.succ) := by
  have heq : 1 + t = t + 1 := Nat.add_comm 1 t
  have hcast : ∀ (n m : ℕ) (h : n = m) (c : Fin m → Bool),
      ramRunFrom prog m st ok c = ramRunFrom prog n st ok (fun i => c (i.cast h)) := by
    rintro n _ rfl c; rfl
  rw [hcast (1 + t) (t + 1) heq coins, ramRunFrom_add prog 1 t st ok]
  simp only [ramRunFrom]
  have h0 : coins ((Fin.castAdd t (Fin.last 0)).cast heq) = coins 0 := by
    congr 1
  have hs : (fun i : Fin t => coins ((Fin.natAdd 1 i).cast heq)) = (fun i : Fin t => coins i.succ) := by
    funext i; congr 1; exact Fin.ext (Nat.add_comm 1 i.1)
  rw [h0, hs]

private lemma ramRunFrom_fst_indep_ok {w : ℕ} (prog : RAMProgram) :
    ∀ (T : ℕ) (st : RAMState w) (ok₁ ok₂ : Bool) (coins : Fin T → Bool),
      (ramRunFrom prog T st ok₁ coins).1 = (ramRunFrom prog T st ok₂ coins).1
  | 0, _, _, _, _ => rfl
  | T + 1, st, ok₁, ok₂, coins => by
    simp only [ramRunFrom]
    rw [ramRunFrom_fst_indep_ok prog T st ok₁ ok₂ (fun i => coins i.castSucc)]

private lemma ramRunFrom_snd_and {w : ℕ} (prog : RAMProgram) :
    ∀ (T : ℕ) (st : RAMState w) (ok : Bool) (coins : Fin T → Bool),
      (ramRunFrom prog T st ok coins).2 = (ok && (ramRunFrom prog T st true coins).2)
  | 0, _, ok, _ => by simp [ramRunFrom]
  | T + 1, st, ok, coins => by
    simp only [ramRunFrom]
    rw [ramRunFrom_fst_indep_ok prog T st ok true (fun i => coins i.castSucc),
        ramRunFrom_snd_and prog T st ok (fun i => coins i.castSucc),
        Bool.and_assoc]

private lemma ramRunFrom_halted {w : ℕ} (prog : RAMProgram) :
    ∀ (T : ℕ) (st : RAMState w) (_hh : st.halted = true) (ok : Bool) (coins : Fin T → Bool),
      (ramRunFrom prog T st ok coins).1 = st ∧
      ((ramRunFrom prog T st ok coins).2 = true ↔ ok = true ∧ ∀ i : Fin T, coins i = false)
  | 0, st, _, ok, _ => by
    simp [ramRunFrom]
  | T + 1, st, hh, ok, coins => by
    have ih := ramRunFrom_halted prog T st hh ok (fun i => coins i.castSucc)
    simp only [ramRunFrom, ih.1, ramStep, hh, ↓reduceIte, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true']
    refine ⟨trivial, ?_⟩
    rw [ih.2]
    constructor
    · rintro ⟨⟨hok, hall⟩, hlast⟩
      refine ⟨hok, fun i => ?_⟩
      refine Fin.lastCases hlast (fun j => hall j) i
    · rintro ⟨hok, hall⟩
      exact ⟨⟨hok, fun j => hall j.castSucc⟩, hall (Fin.last T)⟩

private def ramAcceptFrom {w : ℕ} (prog : RAMProgram) (T : ℕ) (st : RAMState w)
    (coins : Fin T → Bool) : Bool :=
  let r := ramRunFrom prog T st true coins
  r.2 && r.1.halted && r.1.accepted

/-! ## Section 2: `Frag`, `CodeAt`, `DetExec`, and CPS `FragSpec` -/

private structure Frag where
  len : ℕ
  emit : ℕ → List RAMInstr
  len_eq : ∀ base, (emit base).length = len

private def CodeAt (prog : RAMProgram) (base : ℕ) (f : Frag) : Prop :=
  ∀ (i : ℕ) (hi : i < f.len),
    prog[base + i]? = some ((f.emit base)[i]'(by rw [f.len_eq]; exact hi))

private def RawCodeAt (prog : RAMProgram) (base : ℕ) (l : List RAMInstr) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length), prog[base + i]? = some (l[i]'hi)

private lemma codeAt_iff_raw (prog : RAMProgram) (base : ℕ) (f : Frag) :
    CodeAt prog base f ↔ RawCodeAt prog base (f.emit base) := by
  constructor
  · intro h i hi
    have hi' : i < f.len := by rwa [← f.len_eq base]
    exact h i hi'
  · intro h i hi
    exact h i (by rw [f.len_eq]; exact hi)

private lemma rawCodeAt_append_left {prog : RAMProgram} {base : ℕ} {l₁ l₂ : List RAMInstr}
    (h : RawCodeAt prog base (l₁ ++ l₂)) : RawCodeAt prog base l₁ := by
  intro i hi
  have h1 := h i (by simp [Nat.lt_add_right l₂.length hi])
  simpa [List.getElem_append_left hi] using h1

private lemma rawCodeAt_append_right {prog : RAMProgram} {base : ℕ} {l₁ l₂ : List RAMInstr}
    (h : RawCodeAt prog base (l₁ ++ l₂)) : RawCodeAt prog (base + l₁.length) l₂ := by
  intro i hi
  have h1 := h (l₁.length + i) (by simp; omega)
  have hidx : base + (l₁.length + i) = base + l₁.length + i := (Nat.add_assoc _ _ _).symm
  rw [hidx] at h1
  simpa [List.getElem_append_right (Nat.le_add_right l₁.length i)] using h1

private lemma rawCodeAt_get {prog : RAMProgram} {base : ℕ} {l : List RAMInstr}
    (h : RawCodeAt prog base l) (i : ℕ) (hi : i < l.length) :
    prog[base + i]? = some (l[i]'hi) := h i hi

private lemma rawCodeAt_self (l : List RAMInstr) : RawCodeAt l 0 l := by
  intro i hi
  simp [hi]

/-- CPS continuation specification at `(prog, w, memBound, origMem, st)` with budget `T` and
accepting-branch outcomes `(m, outMem)`. -/
private def RunSpec {w : ℕ} (prog : RAMProgram) (memBound : ℕ) (origMem : ℕ → BitVec w)
    (T : ℕ) (st : RAMState w) (m : ℕ) (outMem : Fin m → (ℕ → ℕ)) : Prop :=
  (∀ coins : Fin T → Bool,
    (ramRunFrom prog T st true coins).1.halted = true ∧
    ∀ a : ℕ, memBound ≤ a → (ramRunFrom prog T st true coins).1.mem a = origMem a) ∧
  ∃ e : { coins : Fin T → Bool // ramAcceptFrom prog T st coins = true } ≃ Fin m,
    ∀ (acc : { coins : Fin T → Bool // ramAcceptFrom prog T st coins = true }) (a : ℕ),
      a < memBound →
      (ramRunFrom prog T st true acc.1).1.mem a = BitVec.ofNat w (outMem (e acc) a)

private lemma runSpec_congr_equiv {w : ℕ} {prog : RAMProgram} {memBound T m m' : ℕ}
    {origMem : ℕ → BitVec w} {st : RAMState w}
    {outMem : Fin m → (ℕ → ℕ)} {outMem' : Fin m' → (ℕ → ℕ)}
    (e : Fin m ≃ Fin m') (hout : ∀ i a, a < memBound → outMem i a = outMem' (e i) a)
    (h : RunSpec prog memBound origMem T st m outMem) :
    RunSpec prog memBound origMem T st m' outMem' := by
  rcases h with ⟨hhalt, eAcc, hmem⟩
  refine ⟨hhalt, eAcc.trans e, fun acc a ha => ?_⟩
  rw [hmem acc a ha, hout (eAcc acc) a ha]
  rfl

/-- CPS fragment specification matching all 24 clauses of `halving_ram_compiler`. -/
private def FragSpec (f : Frag) (w FP memBound : ℕ) (mem₀ : ℕ → ℕ)
    (S m : ℕ) (outMem : Fin m → (ℕ → ℕ)) : Prop :=
  (1 ≤ w ∧ FP ≤ memBound ∧ memBound < 2 ^ w ∧
    (∀ a, a < memBound → mem₀ a < 2 ^ w) ∧
    (∀ i a, (a < memBound → outMem i a < 2 ^ w) ∧ (memBound ≤ a → outMem i a = mem₀ a))) ∧
  ∀ (prog : RAMProgram) (base : ℕ), CodeAt prog base f →
    ∀ (st₀ : RAMState w) (S_rem T_tot : ℕ)
      (m_rem : Fin m → ℕ) (out_rem : ∀ i : Fin m, Fin (m_rem i) → (ℕ → ℕ)),
      st₀.halted = false →
      st₀.pc = base →
      st₀.regs 7 = BitVec.ofNat w FP →
      (∀ a, a < memBound → st₀.mem a = BitVec.ofNat w (mem₀ a)) →
      S + S_rem ≤ T_tot →
      (∀ (i : Fin m) (st₁ : RAMState w) (T' : ℕ),
        st₁.halted = false →
        st₁.pc = base + f.len →
        st₁.regs 7 = BitVec.ofNat w FP →
        (∀ a, a < memBound → st₁.mem a = BitVec.ofNat w (outMem i a)) →
        (∀ a, memBound ≤ a → st₁.mem a = st₀.mem a) →
        S_rem ≤ T' →
        RunSpec prog memBound st₀.mem T' st₁ (m_rem i) (out_rem i)) →
      RunSpec prog memBound st₀.mem T_tot st₀ (∑ i : Fin m, m_rem i)
        (fun idx => let p := (finSigmaFinEquiv (n := m_rem)).symm idx; out_rem p.1 p.2)

/-- Deterministic (zero-guess, non-halting) execution of `k` steps preserving `mem ≥ memBound`. -/
private def DetExec {w : ℕ} (prog : RAMProgram) (memBound : ℕ) :
    ℕ → RAMState w → RAMState w → Prop
  | 0, st₀, st₁ => st₀ = st₁
  | k + 1, st₀, st₂ =>
    st₀.halted = false ∧
    ∃ st₁ : RAMState w,
      (∀ c : Bool, ramStep prog st₀ c = (st₁, false)) ∧
      (∀ a : ℕ, memBound ≤ a → st₁.mem a = st₀.mem a) ∧
      DetExec prog memBound k st₁ st₂

private lemma detExec_refl {w : ℕ} (prog : RAMProgram) (memBound : ℕ) (st : RAMState w) :
    DetExec prog memBound 0 st st := rfl

private lemma detExec_trans {w : ℕ} {prog : RAMProgram} {memBound : ℕ} :
    ∀ {k₁ k₂ : ℕ} {st₀ st₁ st₂ : RAMState w},
      DetExec prog memBound k₁ st₀ st₁ →
      DetExec prog memBound k₂ st₁ st₂ →
      DetExec prog memBound (k₁ + k₂) st₀ st₂
  | 0, k₂, st₀, st₁, st₂, h₁, h₂ => by
    subst h₁; simpa [Nat.zero_add] using h₂
  | k₁ + 1, k₂, st₀, st₁, st₂, ⟨hh, st', hstep, hmem, hrest⟩, h₂ => by
    rw [Nat.succ_add]
    exact ⟨hh, st', hstep, hmem, detExec_trans hrest h₂⟩

private lemma detExec_mem_ge {w : ℕ} {prog : RAMProgram} {memBound : ℕ} :
    ∀ {k : ℕ} {st₀ st₁ : RAMState w},
      DetExec prog memBound k st₀ st₁ →
      ∀ a, memBound ≤ a → st₁.mem a = st₀.mem a
  | 0, _, _, h, _, _ => by subst h; rfl
  | _ + 1, _, _, ⟨_, _, _, hmem, hrest⟩, a, ha =>
    (detExec_mem_ge hrest a ha).trans (hmem a ha)

private lemma detExec_run {w : ℕ} {prog : RAMProgram} {memBound : ℕ} :
    ∀ {k : ℕ} {st₀ st₁ : RAMState w},
      DetExec prog memBound k st₀ st₁ →
      ∀ (ok : Bool) (coins : Fin k → Bool),
        (ramRunFrom prog k st₀ ok coins).1 = st₁ ∧
        ((ramRunFrom prog k st₀ ok coins).2 = true ↔ ok = true ∧ ∀ i : Fin k, coins i = false)
  | 0, st₀, st₁, h, ok, _ => by
    subst h; simp [ramRunFrom]
  | k + 1, st₀, st₂, ⟨_, st₁, hstep, _, hrest⟩, ok, coins => by
    rw [ramRunFrom_succ_left, hstep (coins 0)]
    have ih := detExec_run hrest (ok && (false || !(coins 0))) (fun i => coins i.succ)
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hok, hc0⟩, htail⟩
      exact ⟨hok, fun i => Fin.cases hc0 (fun j => htail j) i⟩
    · rintro ⟨hok, hall⟩
      exact ⟨⟨hok, hall 0⟩, fun j => hall j.succ⟩

private lemma cps_prepend_det {w : ℕ} {prog : RAMProgram} {memBound k T m : ℕ}
    {origMem : ℕ → BitVec w} {st₀ st₁ : RAMState w} {outMem : Fin m → (ℕ → ℕ)}
    (hk : k ≤ T)
    (hdet : DetExec prog memBound k st₀ st₁)
    (hspec : RunSpec prog memBound origMem (T - k) st₁ m outMem) :
    RunSpec prog memBound origMem T st₀ m outMem := by
  have hadd : k + (T - k) = T := Nat.add_sub_of_le hk
  have hsplit : ∀ (coins : Fin T → Bool),
      ramRunFrom prog T st₀ true coins =
        let c₁ : Fin k → Bool := fun i => coins ((Fin.castAdd (T - k) i).cast hadd)
        let c₂ : Fin (T - k) → Bool := fun i => coins ((Fin.natAdd k i).cast hadd)
        let r₁ := ramRunFrom prog k st₀ true c₁
        ramRunFrom prog (T - k) r₁.1 r₁.2 c₂ := by
    intro coins
    have hcast : ∀ (n : ℕ) (h : n = T),
        ramRunFrom prog T st₀ true coins = ramRunFrom prog n st₀ true (fun i => coins (i.cast h)) := by
      rintro _ rfl; rfl
    rw [hcast (k + (T - k)) hadd, ramRunFrom_add]
  rcases hspec with ⟨hhalt₁, e₁, hmem₁⟩
  constructor
  · intro coins
    rw [hsplit coins]
    dsimp only
    have hdr := detExec_run hdet true (fun i => coins ((Fin.castAdd (T - k) i).cast hadd))
    rw [hdr.1, ramRunFrom_fst_indep_ok prog (T - k) st₁ _ true]
    exact hhalt₁ _
  · let toSub : { c : Fin T → Bool // ramAcceptFrom prog T st₀ c = true } →
        { c₂ : Fin (T - k) → Bool // ramAcceptFrom prog (T - k) st₁ c₂ = true } := fun acc =>
      ⟨fun i => acc.1 ((Fin.natAdd k i).cast hadd), by
        have hacc := acc.2
        unfold ramAcceptFrom at hacc ⊢
        rw [hsplit acc.1] at hacc
        dsimp only at hacc
        have hdr := detExec_run hdet true (fun i => acc.1 ((Fin.castAdd (T - k) i).cast hadd))
        rw [hdr.1, ramRunFrom_fst_indep_ok prog (T - k) st₁ _ true, ramRunFrom_snd_and] at hacc
        simp only [Bool.and_eq_true] at hacc ⊢
        exact ⟨⟨hacc.1.1.2, hacc.1.2⟩, hacc.2⟩⟩
    let mkC (acc₂ : { c₂ : Fin (T - k) → Bool // ramAcceptFrom prog (T - k) st₁ c₂ = true }) :
        Fin T → Bool := fun i =>
      if hi : i.1 < k then false
      else acc₂.1 ⟨i.1 - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (hadd.symm ▸ i.2)⟩
    let ofSub : { c₂ : Fin (T - k) → Bool // ramAcceptFrom prog (T - k) st₁ c₂ = true } →
        { c : Fin T → Bool // ramAcceptFrom prog T st₀ c = true } := fun acc₂ =>
      ⟨mkC acc₂, by
        unfold ramAcceptFrom
        rw [hsplit (mkC acc₂)]
        dsimp only
        have hc2 : (fun i : Fin (T - k) => mkC acc₂ ((Fin.natAdd k i).cast hadd)) = acc₂.1 := by
          funext i; dsimp only [mkC]
          have hge : ¬(((Fin.natAdd k i).cast hadd).1 < k) := Nat.not_lt.mpr (Nat.le_add_right k i.1)
          rw [dif_neg hge]
          exact congrArg acc₂.1 (Fin.ext (Nat.add_sub_cancel_left k i.1))
        have hdr := detExec_run hdet true (fun i => mkC acc₂ ((Fin.castAdd (T - k) i).cast hadd))
        have hok1 : (ramRunFrom prog k st₀ true (fun i => mkC acc₂ ((Fin.castAdd (T - k) i).cast hadd))).2 = true := by
          rw [hdr.2]; refine ⟨rfl, fun i => ?_⟩; dsimp only [mkC]; exact dif_pos i.2
        rw [hdr.1, hok1, hc2]
        exact acc₂.2⟩
    have hleft : Function.LeftInverse ofSub toSub := by
      intro acc
      apply Subtype.ext; funext i
      dsimp only [ofSub, toSub, mkC]
      split_ifs with hi
      · have hacc := acc.2
        unfold ramAcceptFrom at hacc
        rw [hsplit acc.1] at hacc
        dsimp only at hacc
        have hdr := detExec_run hdet true (fun j => acc.1 ((Fin.castAdd (T - k) j).cast hadd))
        rw [hdr.1, ramRunFrom_snd_and] at hacc
        simp only [Bool.and_eq_true] at hacc
        have hall := (hdr.2.mp hacc.1.1.1).2
        have h0 := hall ⟨i.1, hi⟩
        exact h0.symm
      · have hidx : (Fin.natAdd k ⟨i.1 - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (hadd.symm ▸ i.2)⟩).cast hadd = i :=
          Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
        rw [hidx]
    have hright : Function.RightInverse ofSub toSub := by
      intro acc₂
      apply Subtype.ext; funext i
      dsimp only [ofSub, toSub, mkC]
      have hge : ¬(((Fin.natAdd k i).cast hadd).1 < k) := Nat.not_lt.mpr (Nat.le_add_right k i.1)
      rw [dif_neg hge]
      exact congrArg acc₂.1 (Fin.ext (Nat.add_sub_cancel_left k i.1))
    let eSub : { c : Fin T → Bool // ramAcceptFrom prog T st₀ c = true } ≃
        { c₂ : Fin (T - k) → Bool // ramAcceptFrom prog (T - k) st₁ c₂ = true } :=
      ⟨toSub, ofSub, hleft, hright⟩
    refine ⟨eSub.trans e₁, fun acc a ha => ?_⟩
    rw [hsplit acc.1]
    dsimp only
    have hdr := detExec_run hdet true (fun i => acc.1 ((Fin.castAdd (T - k) i).cast hadd))
    rw [hdr.1, ramRunFrom_fst_indep_ok prog (T - k) st₁ _ true]
    exact hmem₁ (toSub acc) a ha

private lemma cps_prepend_guessBit {w : ℕ} {prog : RAMProgram} {memBound T m₀ m₁ : ℕ}
    {origMem : ℕ → BitVec w} {st₀ : RAMState w} {d : Fin 8}
    {out₀ : Fin m₀ → (ℕ → ℕ)} {out₁ : Fin m₁ → (ℕ → ℕ)}
    (hh : st₀.halted = false)
    (hpc : prog[st₀.pc]? = some (.guessBit d))
    (hspec₀ : RunSpec prog memBound origMem T
      { st₀ with pc := st₀.pc + 1, regs := Function.update st₀.regs d 0 } m₀ out₀)
    (hspec₁ : RunSpec prog memBound origMem T
      { st₀ with pc := st₀.pc + 1, regs := Function.update st₀.regs d (BitVec.ofNat w 1) } m₁ out₁) :
    RunSpec prog memBound origMem (T + 1) st₀ (m₀ + m₁)
      (fun idx =>
        if h : idx.1 < m₀ then out₀ ⟨idx.1, h⟩
        else out₁ ⟨idx.1 - m₀, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.2⟩) := by
  let stF : RAMState w := { st₀ with pc := st₀.pc + 1, regs := Function.update st₀.regs d 0 }
  let stT : RAMState w := { st₀ with pc := st₀.pc + 1, regs := Function.update st₀.regs d (BitVec.ofNat w 1) }
  have hstep : ∀ c : Bool, ramStep prog st₀ c = (if c then stT else stF, true) := by
    intro c
    cases c <;> simp [ramStep, hh, hpc, stF, stT]
  rcases hspec₀ with ⟨hhalt₀, e₀, hmem₀⟩
  rcases hspec₁ with ⟨hhalt₁, e₁, hmem₁⟩
  constructor
  · intro coins
    rw [ramRunFrom_succ_left, hstep (coins 0)]
    simp only [Bool.true_or, Bool.and_true]
    cases coins 0
    · exact hhalt₀ _
    · exact hhalt₁ _
  · let toSum : { c : Fin (T + 1) → Bool // ramAcceptFrom prog (T + 1) st₀ c = true } →
        { c : Fin T → Bool // ramAcceptFrom prog T stF c = true } ⊕
        { c : Fin T → Bool // ramAcceptFrom prog T stT c = true } := fun acc =>
      if hc : acc.1 0 = false then
        Sum.inl ⟨fun i => acc.1 i.succ, by
          have h := acc.2; unfold ramAcceptFrom at h ⊢
          rw [ramRunFrom_succ_left, hstep (acc.1 0), hc] at h; simpa using h⟩
      else
        Sum.inr ⟨fun i => acc.1 i.succ, by
          have hct : acc.1 0 = true := Bool.eq_true_of_not_eq_false hc
          have h := acc.2; unfold ramAcceptFrom at h ⊢
          rw [ramRunFrom_succ_left, hstep (acc.1 0), hct] at h; simpa using h⟩
    let ofSum : { c : Fin T → Bool // ramAcceptFrom prog T stF c = true } ⊕
        { c : Fin T → Bool // ramAcceptFrom prog T stT c = true } →
        { c : Fin (T + 1) → Bool // ramAcceptFrom prog (T + 1) st₀ c = true }
      | Sum.inl a => ⟨Fin.cons false a.1, by
          have ha := a.2; unfold ramAcceptFrom at ha ⊢
          rw [ramRunFrom_succ_left, Fin.cons_zero, hstep false]
          have htail : (fun i : Fin T => (Fin.cons false a.1 : Fin (T + 1) → Bool) i.succ) = a.1 := by
            funext i; simp [Fin.cons]
          rw [htail]; simpa using ha⟩
      | Sum.inr a => ⟨Fin.cons true a.1, by
          have ha := a.2; unfold ramAcceptFrom at ha ⊢
          rw [ramRunFrom_succ_left, Fin.cons_zero, hstep true]
          have htail : (fun i : Fin T => (Fin.cons true a.1 : Fin (T + 1) → Bool) i.succ) = a.1 := by
            funext i; simp [Fin.cons]
          rw [htail]; simpa using ha⟩
    have hleft : Function.LeftInverse ofSum toSum := by
      intro acc; dsimp only [toSum]
      by_cases hc : acc.1 0 = false
      · rw [dif_pos hc]; dsimp only [ofSum]
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => by simp [Fin.cons]) i
        simp [Fin.cons_zero, hc]
      · rw [dif_neg hc]; dsimp only [ofSum]
        have hct : acc.1 0 = true := Bool.eq_true_of_not_eq_false hc
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => by simp [Fin.cons]) i
        simp [Fin.cons_zero, hct]
    have hright : Function.RightInverse ofSum toSum := by
      rintro (a | a)
      · dsimp only [ofSum, toSum]; rw [dif_pos (Fin.cons_zero _ _)]
        refine congrArg Sum.inl (Subtype.ext (funext fun j => by simp [Fin.cons]))
      · dsimp only [ofSum, toSum]
        have hne : ¬((Fin.cons true a.1 : Fin (T + 1) → Bool) 0 = false) := by simp [Fin.cons_zero]
        rw [dif_neg hne]
        refine congrArg Sum.inr (Subtype.ext (funext fun j => by simp [Fin.cons]))
    let eSplit := Equiv.mk toSum ofSum hleft hright
    let eAll := (eSplit.trans (Equiv.sumCongr e₀ e₁)).trans finSumFinEquiv
    refine ⟨eAll, fun acc a ha => ?_⟩
    rw [ramRunFrom_succ_left, hstep (acc.1 0)]
    simp only [Bool.true_or, Bool.and_true]
    change (ramRunFrom prog T (if acc.1 0 = true then stT else stF) true (fun i => acc.1 i.succ)).1.mem a =
      BitVec.ofNat w ((if h : (finSumFinEquiv ((Equiv.sumCongr e₀ e₁) (toSum acc))).1 < m₀ then
          out₀ ⟨(finSumFinEquiv ((Equiv.sumCongr e₀ e₁) (toSum acc))).1, h⟩
        else
          out₁ ⟨(finSumFinEquiv ((Equiv.sumCongr e₀ e₁) (toSum acc))).1 - m₀, _⟩) a)
    by_cases hc : acc.1 0 = false
    · have hto : toSum acc = Sum.inl ⟨fun i => acc.1 i.succ, by
          have h := acc.2; unfold ramAcceptFrom at h ⊢
          rw [ramRunFrom_succ_left, hstep (acc.1 0), hc] at h; simpa using h⟩ := dif_pos hc
      have hst : (if acc.1 0 = true then stT else stF) = stF := by simp [hc]
      rw [hst]
      simp only [hto, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd,
        (e₀ _).2, ↓reduceDIte, Fin.eta]
      exact hmem₀ ⟨fun i => acc.1 i.succ, by
        have h := acc.2; unfold ramAcceptFrom at h ⊢
        rw [ramRunFrom_succ_left, hstep (acc.1 0), hc] at h; simpa [stF] using h⟩ a ha
    · have hct : acc.1 0 = true := Bool.eq_true_of_not_eq_false hc
      let accT : { coins : Fin T → Bool // ramAcceptFrom prog T stT coins = true } :=
        ⟨fun i => acc.1 i.succ, by
          have h := acc.2; unfold ramAcceptFrom at h ⊢
          rw [ramRunFrom_succ_left, hstep (acc.1 0), hct] at h; simpa [stT] using h⟩
      have hto : toSum acc = Sum.inr accT := dif_neg hc
      have hst : (if acc.1 0 = true then stT else stF) = stT := by simp [hct]
      rw [hst]
      simp only [hto, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      have hge : ¬(m₀ + (e₁ accT).1 < m₀) := Nat.not_lt.mpr (Nat.le_add_right m₀ _)
      rw [dif_neg hge]
      have hsub : (⟨m₀ + (e₁ accT).1 - m₀, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Fin.natAdd m₀ (e₁ accT)).2⟩ : Fin m₁) = e₁ accT :=
        Fin.ext (Nat.add_sub_cancel_left m₀ _)
      rw [hsub]
      exact hmem₁ accT a ha

private lemma cps_haltReject {w : ℕ} {prog : RAMProgram} {memBound T : ℕ}
    {origMem : ℕ → BitVec w} {st₀ : RAMState w} {outMem : Fin 0 → (ℕ → ℕ)}
    (hT : 1 ≤ T) (hh : st₀.halted = false) (hpc : prog[st₀.pc]? = some .haltReject)
    (hmem : ∀ a, memBound ≤ a → st₀.mem a = origMem a) :
    RunSpec prog memBound origMem T st₀ 0 outMem := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  have hstep : ∀ c : Bool, ramStep prog st₀ c = ({ st₀ with halted := true, accepted := false }, false) := by
    intro c; unfold ramStep; rw [if_neg (by simp [hh]), hpc]
  have hnoAcc : ∀ (c : Fin (t + 1) → Bool), ramAcceptFrom prog (t + 1) st₀ c ≠ true := by
    intro c h
    unfold ramAcceptFrom at h
    rw [ramRunFrom_succ_left, hstep (c 0)] at h
    dsimp only at h
    have hhh := (ramRunFrom_halted prog t { st₀ with halted := true, accepted := false } rfl
      (true && (false || !(c 0))) (fun i => c i.succ)).1
    rw [hhh] at h; simp at h
  constructor
  · intro coins
    rw [ramRunFrom_succ_left, hstep (coins 0)]
    dsimp only
    have hhh := (ramRunFrom_halted prog t { st₀ with halted := true, accepted := false } rfl
      (true && (false || !(coins 0))) (fun i => coins i.succ)).1
    rw [hhh]
    exact ⟨rfl, hmem⟩
  · refine ⟨⟨fun acc => absurd acc.2 (hnoAcc acc.1), fun i => Fin.elim0 i,
      fun acc => absurd acc.2 (hnoAcc acc.1), fun i => Fin.elim0 i⟩,
      fun acc => absurd acc.2 (hnoAcc acc.1)⟩

private lemma cps_haltAccept {w : ℕ} {prog : RAMProgram} {memBound T : ℕ}
    {origMem : ℕ → BitVec w} {st₀ : RAMState w} {memOut : ℕ → ℕ}
    (hT : 1 ≤ T) (hh : st₀.halted = false) (hpc : prog[st₀.pc]? = some .haltAccept)
    (hmemLt : ∀ a, a < memBound → st₀.mem a = BitVec.ofNat w (memOut a))
    (hmemGe : ∀ a, memBound ≤ a → st₀.mem a = origMem a) :
    RunSpec prog memBound origMem T st₀ 1 (fun _ => memOut) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  have hstep : ∀ c : Bool, ramStep prog st₀ c = ({ st₀ with halted := true, accepted := true }, false) := by
    intro c; unfold ramStep; rw [if_neg (by simp [hh]), hpc]
  constructor
  · intro coins
    rw [ramRunFrom_succ_left, hstep (coins 0)]
    dsimp only
    have hhh := (ramRunFrom_halted prog t { st₀ with halted := true, accepted := true } rfl
      (true && (false || !(coins 0))) (fun i => coins i.succ)).1
    rw [hhh]
    exact ⟨rfl, hmemGe⟩
  · let allF : { c : Fin (t + 1) → Bool // ramAcceptFrom prog (t + 1) st₀ c = true } :=
      ⟨fun _ => false, by
        unfold ramAcceptFrom
        rw [ramRunFrom_succ_left, hstep false]
        dsimp only
        have hhh := ramRunFrom_halted prog t { st₀ with halted := true, accepted := true } rfl true (fun _ => false)
        simp only [Bool.false_or, Bool.not_false, Bool.and_true, hhh.1, Bool.and_true]
        exact hhh.2.mpr ⟨rfl, fun _ => rfl⟩⟩
    refine ⟨⟨fun _ => 0, fun _ => allF, fun acc => ?_, fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2)).symm⟩,
      fun acc a ha => ?_⟩
    · apply Subtype.ext; funext i
      have h := acc.2; unfold ramAcceptFrom at h
      rw [ramRunFrom_succ_left, hstep (acc.1 0)] at h
      have hhh := ramRunFrom_halted prog t { st₀ with halted := true, accepted := true } rfl
        (true && (false || !(acc.1 0))) (fun j => acc.1 j.succ)
      dsimp only at h
      rw [hhh.1] at h
      simp only [Bool.and_true] at h
      have h2 := hhh.2.mp h
      simp only [Bool.false_or, Bool.true_and, Bool.not_eq_true'] at h2
      exact (Fin.cases (motive := fun i => acc.1 i = false) h2.1 (fun j => h2.2 j) i).symm
    · rw [ramRunFrom_succ_left, hstep (acc.1 0)]
      dsimp only
      have hhh := (ramRunFrom_halted prog t { st₀ with halted := true, accepted := true } rfl
        (true && (false || !(acc.1 0))) (fun j => acc.1 j.succ)).1
      rw [hhh]
      exact hmemLt a ha

/-- Lift a deterministic fragment execution directly to `FragSpec`. -/
private lemma fragSpec_of_det {f : Frag} {w FP memBound S : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hw : 1 ≤ w) (hFP : FP ≤ memBound) (hMB : memBound < 2 ^ w)
    (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w)
    (hMem₁ : ∀ a, (a < memBound → mem₁ a < 2 ^ w) ∧ (memBound ≤ a → mem₁ a = mem₀ a))
    (hrun : ∀ (prog : RAMProgram) (base : ℕ), CodeAt prog base f →
      ∀ (st₀ : RAMState w),
        st₀.halted = false → st₀.pc = base → st₀.regs 7 = BitVec.ofNat w FP →
        (∀ a, a < memBound → st₀.mem a = BitVec.ofNat w (mem₀ a)) →
        ∃ (k : ℕ) (st₁ : RAMState w),
          k ≤ S ∧ DetExec prog memBound k st₀ st₁ ∧
          st₁.halted = false ∧ st₁.pc = base + f.len ∧
          st₁.regs 7 = BitVec.ofNat w FP ∧
          (∀ a, a < memBound → st₁.mem a = BitVec.ofNat w (mem₁ a))) :
    FragSpec f w FP memBound mem₀ S 1 (fun _ => mem₁) := by
  refine ⟨⟨hw, hFP, hMB, hMem₀, fun _ => hMem₁⟩, ?_⟩
  intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
  obtain ⟨k, st₁, hkS, hdet, hh₁, hpc₁, hr7₁, hmem₁⟩ := hrun prog base hcode st₀ hh hpc hr7 hmem0
  have hge₁ : ∀ a, memBound ≤ a → st₁.mem a = st₀.mem a := detExec_mem_ge hdet
  have hspec₁ := hcont 0 st₁ (T_tot - k) hh₁ hpc₁ hr7₁ hmem₁ hge₁ (by omega)
  have hspec₀ := cps_prepend_det (by omega) hdet hspec₁
  let e1 : Fin (m_rem 0) ≃ Fin (∑ i : Fin 1, m_rem i) :=
    (Equiv.uniqueSigma (fun i : Fin 1 => Fin (m_rem i))).symm.trans (finSigmaFinEquiv (n := m_rem))
  refine runSpec_congr_equiv e1 (fun j a _ => ?_) hspec₀
  dsimp only [e1, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-! ## Section 3: Single-instruction `DetExec` lemmas & BitVec helpers -/

private lemma ramState_ext {w : ℕ} {s₁ s₂ : RAMState w}
    (hpc : s₁.pc = s₂.pc) (hr : s₁.regs = s₂.regs) (hm : s₁.mem = s₂.mem)
    (hh : s₁.halted = s₂.halted) (ha : s₁.accepted = s₂.accepted) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

private lemma detExec_eq_right {w : ℕ} {prog : RAMProgram} {memBound k : ℕ} {st₀ st₁ st₁' : RAMState w}
    (h : DetExec prog memBound k st₀ st₁) (heq : st₁ = st₁') : DetExec prog memBound k st₀ st₁' :=
  heq ▸ h

private lemma detExec_loadImm {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d : Fin 8} {val : ℕ}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.loadImm d val)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w val) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w val) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_loadMem {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d a : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.loadMem d a)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_storeMem {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {a s : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.storeMem a s))
    (haddr : (st.regs a).toNat < memBound) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) } :=
  ⟨hh, { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun i hi => by
    have hne : i ≠ (st.regs a).toNat := by omega
    simp [Function.update_of_ne hne], rfl⟩

private lemma detExec_add {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.add d a b)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_sub {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.sub d a b)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_xor {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.xor d a b)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_shl {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.shl d a b)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_shr {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.shr d a b)) :
    DetExec prog memBound 1 st
      { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) } :=
  ⟨hh, { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma detExec_branchLt {w : ℕ} {prog : RAMProgram} {memBound : ℕ}
    {st : RAMState w} {a b : Fin 8} {tgt : ℕ}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.branchLt a b tgt)) :
    DetExec prog memBound 1 st
      { st with pc := if (st.regs a).toNat < (st.regs b).toNat then tgt else st.pc + 1 } :=
  ⟨hh, { st with pc := if (st.regs a).toNat < (st.regs b).toNat then tgt else st.pc + 1 },
    fun _ => by unfold ramStep; rw [if_neg (by simp [hh]), hpc], fun _ _ => rfl, rfl⟩

private lemma bv_toNat_ofNat_lt {w n : ℕ} (h : n < 2 ^ w) :
    (BitVec.ofNat w n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private lemma bv_add_ofNat {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private lemma bv_sub_ofNat_of_le {w a b : ℕ} (ha : a < 2 ^ w) (hba : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ w := Nat.lt_of_le_of_lt hba ha
  rw [BitVec.toNat_sub, bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt hb,
      bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  have h1 : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma bv_xor_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a ^^^ BitVec.ofNat w b = BitVec.ofNat w (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt hb,
      bv_toNat_ofNat_lt (Nat.xor_lt_two_pow ha hb)]

private lemma bv_shl_ofNat {w a s : ℕ} (ha : a < 2 ^ w) :
    BitVec.ofNat w a <<< s = BitVec.ofNat w (a <<< s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_toNat_ofNat_lt ha, BitVec.toNat_ofNat]

private lemma bv_shr_ofNat {w a s : ℕ} (ha : a < 2 ^ w) :
    BitVec.ofNat w a >>> s = BitVec.ofNat w (a >>> s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_toNat_ofNat_lt ha,
      bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le a s) ha)]

private lemma bv_mod_two_sub {w a : ℕ} (ha : a < 2 ^ w) :
    BitVec.ofNat w a - ((BitVec.ofNat w a >>> 1) <<< 1) = BitVec.ofNat w (a % 2) := by
  rw [bv_shr_ofNat ha, bv_shl_ofNat (Nat.lt_of_le_of_lt (Nat.shiftRight_le a 1) ha)]
  have hshr : (a >>> 1) <<< 1 = 2 * (a / 2) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; simp [Nat.mul_comm]
  rw [hshr]
  have hle : 2 * (a / 2) ≤ a := Nat.mul_div_le a 2
  rw [bv_sub_ofNat_of_le ha hle]
  congr 1; omega

/-- Reusable 3-instruction frame-variable load: `tmp := FP + v; dst := mem[tmp]`. -/
private def emitLoadVar (tmp dst : Fin 8) (v : ℕ) : List RAMInstr :=
  [.loadImm tmp v, .add tmp 7 tmp, .loadMem dst tmp]

/-- Reusable 3-instruction frame-variable store: `tmp := FP + v; mem[tmp] := src`. -/
private def emitStoreVar (tmp src : Fin 8) (v : ℕ) : List RAMInstr :=
  [.loadImm tmp v, .add tmp 7 tmp, .storeMem tmp src]

/-- Reusable 3-instruction unconditional jump: `t0 := 0; t1 := 1; branchLt t0 t1 tgt`. -/
private def emitJump (t0 t1 : Fin 8) (tgt : ℕ) : List RAMInstr :=
  [.loadImm t0 0, .loadImm t1 1, .branchLt t0 t1 tgt]

private lemma detExec_loadVar {w FP memBound base v : ℕ} {prog : RAMProgram}
    {st : RAMState w} {tmp dst : Fin 8}
    (hcode : RawCodeAt prog base (emitLoadVar tmp dst v))
    (htmp7 : tmp ≠ 7) (hMB : memBound < 2 ^ w) (hv : FP + v < memBound)
    (hh : st.halted = false) (hpc : st.pc = base) (hr7 : st.regs 7 = BitVec.ofNat w FP) :
    DetExec prog memBound 3 st
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs tmp (BitVec.ofNat w (FP + v)))
          dst (st.mem (FP + v)) } := by
  have h0 := hcode 0 (by simp [emitLoadVar])
  have h1 := hcode 1 (by simp [emitLoadVar])
  have h2 := hcode 2 (by simp [emitLoadVar])
  simp only [emitLoadVar, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2
  have d0 := detExec_loadImm (memBound := memBound) hh (by rwa [hpc])
  have d1 := detExec_add (memBound := memBound) (st := { st with pc := st.pc + 1, regs := Function.update st.regs tmp (BitVec.ofNat w v) })
    hh (by simpa [hpc] using h1)
  have d01 := detExec_trans d0 d1
  have hr7' : Function.update st.regs tmp (BitVec.ofNat w v) 7 = BitVec.ofNat w FP := by
    rw [Function.update_of_ne htmp7.symm, hr7]
  have htmp' : Function.update st.regs tmp (BitVec.ofNat w v) tmp = BitVec.ofNat w v :=
    Function.update_self tmp _ st.regs
  have hregs1 : Function.update (Function.update st.regs tmp (BitVec.ofNat w v)) tmp
      (Function.update st.regs tmp (BitVec.ofNat w v) 7 + Function.update st.regs tmp (BitVec.ofNat w v) tmp) =
      Function.update st.regs tmp (BitVec.ofNat w (FP + v)) := by
    rw [hr7', htmp', bv_add_ofNat, Function.update_idem]
  have d2 := detExec_loadMem (memBound := memBound)
    (st := { st with pc := base + 2, regs := Function.update st.regs tmp (BitVec.ofNat w (FP + v)) })
    hh (by simpa using h2)
  have haddr : (Function.update st.regs tmp (BitVec.ofNat w (FP + v)) tmp).toNat = FP + v := by
    rw [Function.update_self, bv_toNat_ofNat_lt (Nat.lt_trans hv hMB)]
  have d01' : DetExec prog memBound 2 st
      { st with pc := base + 2, regs := Function.update st.regs tmp (BitVec.ofNat w (FP + v)) } :=
    detExec_eq_right d01 (ramState_ext (by dsimp; omega) hregs1 rfl rfl rfl)
  have d012 := detExec_trans d01' d2
  exact detExec_eq_right d012 (ramState_ext rfl (by dsimp; rw [haddr]) rfl rfl rfl)

private lemma detExec_storeVar {w FP memBound base v : ℕ} {prog : RAMProgram}
    {st : RAMState w} {tmp src : Fin 8}
    (hcode : RawCodeAt prog base (emitStoreVar tmp src v))
    (htmp7 : tmp ≠ 7) (htmps : tmp ≠ src) (hMB : memBound < 2 ^ w) (hv : FP + v < memBound)
    (hh : st.halted = false) (hpc : st.pc = base) (hr7 : st.regs 7 = BitVec.ofNat w FP) :
    DetExec prog memBound 3 st
      { st with
        pc := base + 3
        regs := Function.update st.regs tmp (BitVec.ofNat w (FP + v))
        mem := Function.update st.mem (FP + v) (st.regs src) } := by
  have h0 := hcode 0 (by simp [emitStoreVar])
  have h1 := hcode 1 (by simp [emitStoreVar])
  have h2 := hcode 2 (by simp [emitStoreVar])
  simp only [emitStoreVar, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2
  have d0 := detExec_loadImm (memBound := memBound) hh (by rwa [hpc])
  have d1 := detExec_add (memBound := memBound) (st := { st with pc := st.pc + 1, regs := Function.update st.regs tmp (BitVec.ofNat w v) })
    hh (by simpa [hpc] using h1)
  have d01 := detExec_trans d0 d1
  have hr7' : Function.update st.regs tmp (BitVec.ofNat w v) 7 = BitVec.ofNat w FP := by
    rw [Function.update_of_ne htmp7.symm, hr7]
  have htmp' : Function.update st.regs tmp (BitVec.ofNat w v) tmp = BitVec.ofNat w v :=
    Function.update_self tmp _ st.regs
  have hregs1 : Function.update (Function.update st.regs tmp (BitVec.ofNat w v)) tmp
      (Function.update st.regs tmp (BitVec.ofNat w v) 7 + Function.update st.regs tmp (BitVec.ofNat w v) tmp) =
      Function.update st.regs tmp (BitVec.ofNat w (FP + v)) := by
    rw [hr7', htmp', bv_add_ofNat, Function.update_idem]
  have haddr : (Function.update st.regs tmp (BitVec.ofNat w (FP + v)) tmp).toNat = FP + v := by
    rw [Function.update_self, bv_toNat_ofNat_lt (Nat.lt_trans hv hMB)]
  have d01' : DetExec prog memBound 2 st
      { st with pc := base + 2, regs := Function.update st.regs tmp (BitVec.ofNat w (FP + v)) } :=
    detExec_eq_right d01 (ramState_ext (by dsimp; omega) hregs1 rfl rfl rfl)
  have d2 := detExec_storeMem (memBound := memBound)
    (st := { st with pc := base + 2, regs := Function.update st.regs tmp (BitVec.ofNat w (FP + v)) })
    hh (by simpa using h2) (by rwa [haddr])
  have hsrc : Function.update st.regs tmp (BitVec.ofNat w (FP + v)) src = st.regs src :=
    Function.update_of_ne htmps.symm _ st.regs
  have d012 := detExec_trans d01' d2
  exact detExec_eq_right d012 (ramState_ext rfl rfl (by dsimp; rw [haddr, hsrc]) rfl rfl)

private lemma detExec_jump {w memBound base tgt : ℕ} {prog : RAMProgram}
    {st : RAMState w} {t0 t1 : Fin 8}
    (hcode : RawCodeAt prog base (emitJump t0 t1 tgt))
    (hw : 1 ≤ w) (hne : t0 ≠ t1)
    (hh : st.halted = false) (hpc : st.pc = base) :
    DetExec prog memBound 3 st
      { st with
        pc := tgt
        regs := Function.update (Function.update st.regs t0 (BitVec.ofNat w 0)) t1 (BitVec.ofNat w 1) } := by
  have h0 := hcode 0 (by simp [emitJump])
  have h1 := hcode 1 (by simp [emitJump])
  have h2 := hcode 2 (by simp [emitJump])
  simp only [emitJump, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2
  have d0 := detExec_loadImm (memBound := memBound) hh (by rwa [hpc])
  let st1 : RAMState w := { st with pc := base + 1, regs := Function.update st.regs t0 (BitVec.ofNat w 0) }
  have d0' : DetExec prog memBound 1 st st1 :=
    detExec_eq_right d0 (ramState_ext (by dsimp [st1]; omega) rfl rfl rfl rfl)
  have d1 := detExec_loadImm (memBound := memBound) (st := st1) hh (by simpa [st1] using h1)
  have d01 := detExec_trans d0' d1
  let st2 : RAMState w :=
    { st with pc := base + 2, regs := Function.update (Function.update st.regs t0 (BitVec.ofNat w 0)) t1 (BitVec.ofNat w 1) }
  have d01' : DetExec prog memBound 2 st st2 :=
    detExec_eq_right d01 (ramState_ext rfl rfl rfl rfl rfl)
  have d2 := detExec_branchLt (memBound := memBound) (st := st2) hh (by simpa [st2] using h2)
  have h01 : (st2.regs t0).toNat < (st2.regs t1).toNat := by
    dsimp only [st2]
    rw [Function.update_of_ne hne, Function.update_self, Function.update_self,
        bv_toNat_ofNat_lt (Nat.two_pow_pos w),
        bv_toNat_ofNat_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw))]
    omega
  have d012 := detExec_trans d01' d2
  exact detExec_eq_right d012 (ramState_ext (by dsimp [st2]; rw [if_pos h01]) rfl rfl rfl rfl)

/-! ## Section 4: Straight-Line Primitives (`fSkip` .. `fShr`, `fTestBit`) -/

private def fSkip : Frag where
  len := 0
  emit := fun _ => []
  len_eq := fun _ => rfl

private lemma spec_fSkip {w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hFP : FP ≤ memBound) (hMB : memBound < 2 ^ w)
    (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w) :
    FragSpec fSkip w FP memBound mem₀ 0 1 (fun _ => mem₀) := by
  refine fragSpec_of_det hw hFP hMB hMem₀ (fun a => ⟨hMem₀ a, fun _ => rfl⟩) ?_
  intro prog base _ st₀ hh hpc hr7 hmem0
  exact ⟨0, st₀, le_rfl, rfl, hh, hpc, hr7, hmem0⟩

private def fSet (dst val : ℕ) : Frag where
  len := 4
  emit := fun _ => [.loadImm 0 val] ++ emitStoreVar 6 0 dst
  len_eq := fun _ => rfl

private lemma spec_fSet {dst val w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (hMB : memBound < 2 ^ w)
    (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w) :
    FragSpec (fSet dst val) w FP memBound mem₀ 10 1
      (fun _ => Function.update mem₀ (FP + dst) (val % 2 ^ w)) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun a => ⟨fun ha => ?_, fun ha => ?_⟩) ?_
  · by_cases heq : a = FP + dst
    · subst heq; simp [Nat.mod_lt _ (Nat.two_pow_pos w)]
    · rw [Function.update_of_ne heq]; exact hMem₀ a ha
  · have hne : a ≠ FP + dst := by omega
    rw [Function.update_of_ne hne]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fSet dst val)).mp hcode
    dsimp only [fSet] at hraw
    have h0 := (rawCodeAt_append_left hraw) 0 (by simp)
    have hst := rawCodeAt_append_right hraw
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hst
    have d0 := detExec_loadImm (memBound := memBound) hh (by simpa [hpc] using h0)
    let st1 : RAMState w := { st₀ with pc := base + 1, regs := Function.update st₀.regs 0 (BitVec.ofNat w val) }
    have d0' : DetExec prog memBound 1 st₀ st1 :=
      detExec_eq_right d0 (ramState_ext (by dsimp [st1]; omega) rfl rfl rfl rfl)
    have d1 := detExec_storeVar (st := st1) hst (by decide) (by decide) hMB hdst hh rfl
      (by simp [st1, hr7])
    refine ⟨4, _, by omega, detExec_trans d0' d1,
      hh, by dsimp [fSet], ?_, ?_⟩
    · simp [st1, hr7]
    · intro a ha
      by_cases heq : a = FP + dst
      · subst heq
        simp only [st1, Function.update_self]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      · simp [st1, Function.update_of_ne heq, hmem0 a ha]

private def fCopy (dst src : ℕ) : Frag where
  len := 6
  emit := fun _ => emitLoadVar 6 0 src ++ emitStoreVar 6 0 dst
  len_eq := fun _ => rfl

private lemma spec_fCopy {dst src w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (hsrc : FP + src < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w) :
    FragSpec (fCopy dst src) w FP memBound mem₀ 10 1
      (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + src))) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun a => ⟨fun ha => ?_, fun ha => ?_⟩) ?_
  · by_cases heq : a = FP + dst
    · subst heq; simp [hMem₀ (FP + src) hsrc]
    · rw [Function.update_of_ne heq]; exact hMem₀ a ha
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fCopy dst src)).mp hcode
    dsimp [fCopy] at hraw
    have d0 := detExec_loadVar (rawCodeAt_append_left hraw) (by decide) hMB hsrc hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with
        pc := base + 3
        regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + src))) 0 (st₀.mem (FP + src)) }
    have d1 := detExec_storeVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hraw)
      (by decide) (by decide) hMB hdst hh rfl (by simp [st1, hr7])
    refine ⟨6, _, by omega, detExec_trans d0 d1, hh, by dsimp [fCopy], by simp [st1, hr7], fun a ha => ?_⟩
    by_cases heq : a = FP + dst
    · subst heq; simp [st1, Function.update_self, hmem0 (FP + src) hsrc]
    · simp [st1, Function.update_of_ne heq, hmem0 a ha]

private def fLoad (dst addrVar : ℕ) : Frag where
  len := 7
  emit := fun _ => emitLoadVar 6 0 addrVar ++ [.loadMem 1 0] ++ emitStoreVar 6 1 dst
  len_eq := fun _ => rfl

private lemma spec_fLoad {dst addrVar w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (haddrV : FP + addrVar < memBound)
    (haddr : mem₀ (FP + addrVar) < memBound) (hMB : memBound < 2 ^ w)
    (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w) :
    FragSpec (fLoad dst addrVar) w FP memBound mem₀ 12 1
      (fun _ => Function.update mem₀ (FP + dst) (mem₀ (mem₀ (FP + addrVar)))) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun a => ⟨fun ha => ?_, fun ha => ?_⟩) ?_
  · by_cases heq : a = FP + dst
    · subst heq; simp [hMem₀ _ haddr]
    · rw [Function.update_of_ne heq]; exact hMem₀ a ha
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fLoad dst addrVar)).mp hcode
    dsimp [fLoad] at hraw
    have hraw01 := rawCodeAt_append_left hraw
    have hraw2 := rawCodeAt_append_right hraw
    have d0 := detExec_loadVar (rawCodeAt_append_left hraw01) (by decide) hMB haddrV hh hpc hr7
    have h1code := (rawCodeAt_append_right hraw01) 0 (by decide)
    let st1 : RAMState w :=
      { st₀ with
        pc := base + 3
        regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + addrVar))) 0 (st₀.mem (FP + addrVar)) }
    have d1 := detExec_loadMem (memBound := memBound) (st := st1) (d := 1) (a := 0)
      hh (by simpa [st1, emitLoadVar] using h1code)
    have haddrNat : (st1.regs 0).toNat = mem₀ (FP + addrVar) := by
      simp [st1, hmem0 _ haddrV, bv_toNat_ofNat_lt (Nat.lt_trans haddr hMB)]
    let st2 : RAMState w := { st1 with pc := base + 4, regs := Function.update st1.regs 1 (st1.mem (st1.regs 0).toNat) }
    have d1' : DetExec prog memBound 1 st1 st2 :=
      detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have d2 := detExec_storeVar (st := st2) (by simpa [emitLoadVar] using hraw2)
      (by decide) (by decide) hMB hdst hh rfl (by simp [st2, st1, hr7])
    refine ⟨7, _, by omega, detExec_trans (detExec_trans d0 d1') d2,
      hh, by dsimp [fLoad], by simp [st2, st1, hr7], fun a ha => ?_⟩
    by_cases heq : a = FP + dst
    · subst heq; dsimp only; rw [Function.update_self, Function.update_self]; dsimp only [st2]; rw [Function.update_self, haddrNat]
      exact hmem0 _ haddr
    · dsimp only; rw [Function.update_of_ne heq, Function.update_of_ne heq]; exact hmem0 a ha

private def fStore (addrVar srcVar : ℕ) : Frag where
  len := 7
  emit := fun _ => emitLoadVar 6 0 addrVar ++ emitLoadVar 6 1 srcVar ++ [.storeMem 0 1]
  len_eq := fun _ => rfl

private lemma spec_fStore {addrVar srcVar w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (haddrV : FP + addrVar < memBound) (hsrcV : FP + srcVar < memBound)
    (haddr : mem₀ (FP + addrVar) < memBound) (hMB : memBound < 2 ^ w)
    (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w) :
    FragSpec (fStore addrVar srcVar) w FP memBound mem₀ 12 1
      (fun _ => Function.update mem₀ (mem₀ (FP + addrVar)) (mem₀ (FP + srcVar))) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun a => ⟨fun ha => ?_, fun ha => ?_⟩) ?_
  · by_cases heq : a = mem₀ (FP + addrVar)
    · subst heq; simp [hMem₀ _ hsrcV]
    · rw [Function.update_of_ne heq]; exact hMem₀ a ha
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fStore addrVar srcVar)).mp hcode
    dsimp [fStore] at hraw
    have hraw01 := rawCodeAt_append_left hraw
    have hraw2 := rawCodeAt_append_right hraw
    have d0 := detExec_loadVar (rawCodeAt_append_left hraw01) (by decide) hMB haddrV hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with
        pc := base + 3
        regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + addrVar))) 0 (st₀.mem (FP + addrVar)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hraw01)
      (by decide) hMB hsrcV hh rfl (by simp [st1, hr7])
    have hst2code := hraw2 0 (by decide)
    let st2 : RAMState w :=
      { st1 with
        pc := base + 6
        regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + srcVar))) 1 (st1.mem (FP + srcVar)) }
    have d1' : DetExec prog memBound 3 st1 st2 :=
      detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have haddrNat : (st2.regs 0).toNat = mem₀ (FP + addrVar) := by
      simp [st2, st1, hmem0 _ haddrV, bv_toNat_ofNat_lt (Nat.lt_trans haddr hMB)]
    have d2 := detExec_storeMem (memBound := memBound) (st := st2) (a := 0) (s := 1)
      hh (by simpa [st2, emitLoadVar] using hst2code) (by rw [haddrNat]; exact haddr)
    refine ⟨7, _, by omega, detExec_trans (detExec_trans d0 d1') d2,
      hh, by dsimp [fStore, st2], by simp [st2, st1, hr7], fun a ha => ?_⟩
    by_cases heq : a = mem₀ (FP + addrVar)
    · subst heq; dsimp only; rw [haddrNat, Function.update_self, Function.update_self]
      dsimp only [st2]; rw [Function.update_self]; exact hmem0 _ hsrcV
    · dsimp only; rw [haddrNat, Function.update_of_ne heq, Function.update_of_ne heq]; exact hmem0 a ha

private def fStoreAbs0 (srcVar : ℕ) : Frag where
  len := 5
  emit := fun _ => emitLoadVar 6 1 srcVar ++ [.loadImm 0 0, .storeMem 0 1]
  len_eq := fun _ => rfl

private lemma spec_fStoreAbs0 {srcVar w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (h0 : 0 < memBound) (hsrcV : FP + srcVar < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ a, a < memBound → mem₀ a < 2 ^ w) :
    FragSpec (fStoreAbs0 srcVar) w FP memBound mem₀ 10 1
      (fun _ => Function.update mem₀ 0 (mem₀ (FP + srcVar))) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun a => ⟨fun ha => ?_, fun ha => ?_⟩) ?_
  · by_cases heq : a = 0
    · subst heq; simp [hMem₀ _ hsrcV]
    · rw [Function.update_of_ne heq]; exact hMem₀ a ha
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fStoreAbs0 srcVar)).mp hcode
    dsimp [fStoreAbs0] at hraw
    have d0 := detExec_loadVar (rawCodeAt_append_left hraw) (by decide) hMB hsrcV hh hpc hr7
    have hr := rawCodeAt_append_right hraw
    let st1 : RAMState w :=
      { st₀ with
        pc := base + 3
        regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + srcVar))) 1 (st₀.mem (FP + srcVar)) }
    have d1 := detExec_loadImm (memBound := memBound) (st := st1) (d := 0) (val := 0)
      hh (by simpa [st1, emitLoadVar] using hr 0 (by decide))
    let st2 : RAMState w := { st1 with pc := base + 4, regs := Function.update st1.regs 0 (BitVec.ofNat w 0) }
    have d1' : DetExec prog memBound 1 st1 st2 :=
      detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have d2 := detExec_storeMem (memBound := memBound) (st := st2) (a := 0) (s := 1)
      hh (by simpa [st2, emitLoadVar] using hr 1 (by decide)) (by simpa [st2, bv_toNat_ofNat_lt (Nat.two_pow_pos w)] using h0)
    refine ⟨5, _, by omega, detExec_trans (detExec_trans d0 d1') d2,
      hh, by dsimp [fStoreAbs0, st2], by simp [st2, st1, hr7], fun a ha => ?_⟩
    by_cases heq : a = 0
    · subst heq; simp [st2, st1, bv_toNat_ofNat_lt (Nat.two_pow_pos w), hmem0 _ hsrcV]
    · simp [st2, st1, bv_toNat_ofNat_lt (Nat.two_pow_pos w), Function.update_of_ne heq, hmem0 a ha]

/-- Helper for binary register operations `r0 := op r0 r1` on variables `a, b → dst`. -/
private def fBinOp (op : RAMInstr) (dst a b : ℕ) : Frag where
  len := 10
  emit := fun _ => emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [op] ++ emitStoreVar 6 0 dst
  len_eq := fun _ => rfl

private lemma spec_fBinOp {op : RAMInstr} {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    {val : ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w)
    (hval : val < 2 ^ w)
    (hop : ∀ (prog : RAMProgram) (st : RAMState w),
      st.halted = false → prog[st.pc]? = some op →
      st.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) →
      st.regs 1 = BitVec.ofNat w (mem₀ (FP + b)) →
      DetExec prog memBound 1 st
        { st with pc := st.pc + 1, regs := Function.update st.regs 0 (BitVec.ofNat w val) }) :
    FragSpec (fBinOp op dst a b) w FP memBound mem₀ 15 1
      (fun _ => Function.update mem₀ (FP + dst) val) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases heq : i = FP + dst
    · subst heq; simp [hval]
    · rw [Function.update_of_ne heq]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fBinOp op dst a b)).mp hcode
    dsimp [fBinOp] at hraw
    have h012 := rawCodeAt_append_left hraw
    have h3 := rawCodeAt_append_right hraw
    have h01 := rawCodeAt_append_left h012
    have h2 := rawCodeAt_append_right h012
    have d0 := detExec_loadVar (rawCodeAt_append_left h01) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with
        pc := base + 3
        regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right h01)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with
        pc := base + 6
        regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 :=
      detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have d2 := hop prog st2 hh (by simpa [st2, emitLoadVar] using h2 0 (by simp))
      (by simp [st2, st1, hmem0 _ ha]) (by simp [st2, st1, hmem0 _ hb])
    let st3 : RAMState w := { st2 with pc := base + 7, regs := Function.update st2.regs 0 (BitVec.ofNat w val) }
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right d2 (ramState_ext rfl rfl rfl rfl rfl)
    have d3 := detExec_storeVar (st := st3) (by simpa [emitLoadVar] using h3)
      (by decide) (by decide) hMB hdst hh rfl (by simp [st3, st2, st1, hr7])
    refine ⟨10, _, by omega,
      detExec_trans (detExec_trans (detExec_trans d0 d1') d2') d3,
      hh, by dsimp [fBinOp], by simp [st3, st2, st1, hr7], fun i hi => ?_⟩
    by_cases heq : i = FP + dst
    · subst heq; simp [st3, st2, st1, Function.update_self]
    · simp [st3, st2, st1, Function.update_of_ne heq, hmem0 i hi]

private def fAdd (dst a b : ℕ) : Frag := fBinOp (.add 0 0 1) dst a b
private def fSub (dst a b : ℕ) : Frag := fBinOp (.sub 0 0 1) dst a b
private def fXor (dst a b : ℕ) : Frag := fBinOp (.xor 0 0 1) dst a b
private def fShl (dst a b : ℕ) : Frag := fBinOp (.shl 0 0 1) dst a b
private def fShr (dst a b : ℕ) : Frag := fBinOp (.shr 0 0 1) dst a b

private lemma spec_fAdd {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fAdd dst a b) w FP memBound mem₀ 15 1
      (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) + mem₀ (FP + b)) % 2 ^ w)) :=
  spec_fBinOp hw hdst ha hb hMB hMem₀ (Nat.mod_lt _ (Nat.two_pow_pos w)) fun prog st hh hpc hr0 hr1 => by
    have d := detExec_add (memBound := memBound) (d := 0) (a := 0) (b := 1) hh hpc
    have hval : st.regs 0 + st.regs 1 = BitVec.ofNat w ((mem₀ (FP + a) + mem₀ (FP + b)) % 2 ^ w) := by
      rw [hr0, hr1, bv_add_ofNat]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    simpa [hval] using d

private lemma spec_fSub {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hle : mem₀ (FP + b) ≤ mem₀ (FP + a))
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fSub dst a b) w FP memBound mem₀ 15 1
      (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) - mem₀ (FP + b))) :=
  spec_fBinOp hw hdst ha hb hMB hMem₀ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hMem₀ _ ha))
    fun prog st hh hpc hr0 hr1 => by
      have d := detExec_sub (memBound := memBound) (d := 0) (a := 0) (b := 1) hh hpc
      have hval : st.regs 0 - st.regs 1 = BitVec.ofNat w (mem₀ (FP + a) - mem₀ (FP + b)) := by
        rw [hr0, hr1, bv_sub_ofNat_of_le (hMem₀ _ ha) hle]
      simpa [hval] using d

private lemma spec_fXor {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fXor dst a b) w FP memBound mem₀ 15 1
      (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) ^^^ mem₀ (FP + b))) :=
  spec_fBinOp hw hdst ha hb hMB hMem₀ (Nat.xor_lt_two_pow (hMem₀ _ ha) (hMem₀ _ hb))
    fun prog st hh hpc hr0 hr1 => by
      have d := detExec_xor (memBound := memBound) (d := 0) (a := 0) (b := 1) hh hpc
      have hval : st.regs 0 ^^^ st.regs 1 = BitVec.ofNat w (mem₀ (FP + a) ^^^ mem₀ (FP + b)) := by
        rw [hr0, hr1, bv_xor_ofNat (hMem₀ _ ha) (hMem₀ _ hb)]
      simpa [hval] using d

private lemma spec_fShl {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fShl dst a b) w FP memBound mem₀ 15 1
      (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) <<< mem₀ (FP + b)) % 2 ^ w)) :=
  spec_fBinOp hw hdst ha hb hMB hMem₀ (Nat.mod_lt _ (Nat.two_pow_pos w))
    fun prog st hh hpc hr0 hr1 => by
      have d := detExec_shl (memBound := memBound) (d := 0) (a := 0) (b := 1) hh hpc
      have hval : st.regs 0 <<< (st.regs 1).toNat =
          BitVec.ofNat w ((mem₀ (FP + a) <<< mem₀ (FP + b)) % 2 ^ w) := by
        rw [hr0, hr1, bv_toNat_ofNat_lt (hMem₀ _ hb), bv_shl_ofNat (hMem₀ _ ha)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      simpa [hval] using d

private lemma spec_fShr {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fShr dst a b) w FP memBound mem₀ 15 1
      (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) >>> mem₀ (FP + b))) :=
  spec_fBinOp hw hdst ha hb hMB hMem₀
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (hMem₀ _ ha))
    fun prog st hh hpc hr0 hr1 => by
      have d := detExec_shr (memBound := memBound) (d := 0) (a := 0) (b := 1) hh hpc
      have hval : st.regs 0 >>> (st.regs 1).toNat = BitVec.ofNat w (mem₀ (FP + a) >>> mem₀ (FP + b)) := by
        rw [hr0, hr1, bv_toNat_ofNat_lt (hMem₀ _ hb), bv_shr_ofNat (hMem₀ _ ha)]
      simpa [hval] using d

private def fTestBit (dst a k : ℕ) : Frag where
  len := 14
  emit := fun _ =>
    emitLoadVar 6 0 a ++ emitLoadVar 6 1 k ++
    [.loadImm 2 1, .shr 0 0 1, .shr 3 0 2, .shl 3 3 2, .sub 0 0 3] ++
    emitStoreVar 6 0 dst
  len_eq := fun _ => rfl

private lemma spec_fTestBit {dst a k w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hk : FP + k < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fTestBit dst a k) w FP memBound mem₀ 20 1
      (fun _ => Function.update mem₀ (FP + dst)
        (if Nat.testBit (mem₀ (FP + a)) (mem₀ (FP + k)) then 1 else 0)) := by
  have h1w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have hbit_lt : (if Nat.testBit (mem₀ (FP + a)) (mem₀ (FP + k)) then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases heq : i = FP + dst
    · subst heq; simp [hbit_lt]
    · rw [Function.update_of_ne heq]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fTestBit dst a k)).mp hcode
    dsimp [fTestBit] at hraw
    have h012 := rawCodeAt_append_left hraw
    have h3 := rawCodeAt_append_right hraw
    have h01 := rawCodeAt_append_left h012
    have h2 := rawCodeAt_append_right h012
    have d0 := detExec_loadVar (rawCodeAt_append_left h01) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with
        pc := base + 3
        regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right h01)
      (by decide) hMB hk hh rfl (by simp [st1, hr7])
    let stA : RAMState w :=
      { st1 with
        pc := base + 6
        regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + k))) 1 (st1.mem (FP + k)) }
    have hr0A : stA.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) := by simp [stA, st1, hmem0 _ ha]
    have hr1A : stA.regs 1 = BitVec.ofNat w (mem₀ (FP + k)) := by simp [stA, st1, hmem0 _ hk]
    have hr7A : stA.regs 7 = BitVec.ofNat w FP := by simp [stA, st1, hr7]
    have d2a := detExec_loadImm (memBound := memBound) (st := stA) (d := 2) (val := 1)
      hh (by simpa [stA, emitLoadVar] using h2 0 (by decide))
    let r2a := Function.update stA.regs 2 (BitVec.ofNat w 1)
    have d2b := detExec_shr (memBound := memBound) (st := { stA with pc := base + 7, regs := r2a })
      (d := 0) (a := 0) (b := 1) hh (by simpa [emitLoadVar] using h2 1 (by decide))
    let q := mem₀ (FP + a) >>> mem₀ (FP + k)
    have hq_lt : q < 2 ^ w := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (hMem₀ _ ha)
    have hshr0 : r2a 0 >>> (r2a 1).toNat = BitVec.ofNat w q := by
      simp only [r2a, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2), hr0A, hr1A,
        bv_toNat_ofNat_lt (hMem₀ _ hk), bv_shr_ofNat (hMem₀ _ ha)]; rfl
    let r2b := Function.update r2a 0 (BitVec.ofNat w q)
    have d2c := detExec_shr (memBound := memBound) (st := { stA with pc := base + 8, regs := r2b })
      (d := 3) (a := 0) (b := 2) hh (by simpa [emitLoadVar] using h2 2 (by decide))
    have hshr3 : r2b 0 >>> (r2b 2).toNat = BitVec.ofNat w q >>> 1 := by
      simp [r2b, r2a, bv_toNat_ofNat_lt h1w]
    let r2c := Function.update r2b 3 (BitVec.ofNat w q >>> 1)
    have d2d := detExec_shl (memBound := memBound) (st := { stA with pc := base + 9, regs := r2c })
      (d := 3) (a := 3) (b := 2) hh (by simpa [emitLoadVar] using h2 3 (by decide))
    have hshl3 : r2c 3 <<< (r2c 2).toNat = (BitVec.ofNat w q >>> 1) <<< 1 := by
      simp [r2c, r2b, r2a, bv_toNat_ofNat_lt h1w]
    let r2d := Function.update r2c 3 ((BitVec.ofNat w q >>> 1) <<< 1)
    have d2e := detExec_sub (memBound := memBound) (st := { stA with pc := base + 10, regs := r2d })
      (d := 0) (a := 0) (b := 3) hh (by simpa [emitLoadVar] using h2 4 (by decide))
    have hsub0 : r2d 0 - r2d 3 = BitVec.ofNat w (if Nat.testBit (mem₀ (FP + a)) (mem₀ (FP + k)) then 1 else 0) := by
      have h0d : r2d 0 = BitVec.ofNat w q := by simp [r2d, r2c, r2b]
      have h3d : r2d 3 = (BitVec.ofNat w q >>> 1) <<< 1 := by simp [r2d]
      rw [h0d, h3d, bv_mod_two_sub hq_lt]
      congr 1
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
      change q % 2 = if decide (q % 2 = 1) = true then 1 else 0
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1 <;> simp [*]
    let st2a : RAMState w := { stA with pc := base + 7, regs := r2a }
    let st2b : RAMState w := { stA with pc := base + 8, regs := r2b }
    let st2c : RAMState w := { stA with pc := base + 9, regs := r2c }
    let st2d : RAMState w := { stA with pc := base + 10, regs := r2d }
    let stB : RAMState w := { stA with pc := base + 11, regs := Function.update r2d 0 (BitVec.ofNat w (if Nat.testBit (mem₀ (FP + a)) (mem₀ (FP + k)) then 1 else 0)) }
    have d1' : DetExec prog memBound 3 st1 stA :=
      detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have d2a' : DetExec prog memBound 1 stA st2a :=
      detExec_eq_right d2a (ramState_ext rfl rfl rfl rfl rfl)
    have d2b' : DetExec prog memBound 1 st2a st2b :=
      detExec_eq_right d2b (ramState_ext rfl (by dsimp [st2a, st2b, r2b]; rw [hshr0]) rfl rfl rfl)
    have d2c' : DetExec prog memBound 1 st2b st2c :=
      detExec_eq_right d2c (ramState_ext rfl (by dsimp [st2b, st2c, r2c]; rw [hshr3]) rfl rfl rfl)
    have d2d' : DetExec prog memBound 1 st2c st2d :=
      detExec_eq_right d2d (ramState_ext rfl (by dsimp [st2c, st2d, r2d]; rw [hshl3]) rfl rfl rfl)
    have d2e' : DetExec prog memBound 1 st2d stB :=
      detExec_eq_right d2e (ramState_ext rfl (by dsimp [st2d, stB]; rw [hsub0]) rfl rfl rfl)
    have d2 := detExec_trans (detExec_trans (detExec_trans (detExec_trans d2a' d2b') d2c') d2d') d2e'
    have d3 := detExec_storeVar (st := stB) (by simpa [emitLoadVar] using h3)
      (by decide) (by decide) hMB hdst hh rfl (by simp [stB, r2d, r2c, r2b, r2a, hr7A])
    refine ⟨14, _, by omega,
      detExec_trans (detExec_trans (detExec_trans d0 d1') d2) d3,
      hh, by dsimp [fTestBit], by simp [stB, r2d, r2c, r2b, r2a, hr7A], fun i hi => ?_⟩
    by_cases heq : i = FP + dst
    · subst heq; simp [stB, Function.update_self]
    · simp [stB, stA, st1, Function.update_of_ne heq, hmem0 i hi]

/-! ## Section 5: Logarithmic Register Loops (`fMul`, `fDivMod`, `fAnd`, `fLog2`, `fClog2`) -/

private lemma nat_log_two_div_two_succ {x : ℕ} (hx : 2 ≤ x) :
    Nat.log 2 (x / 2) + 1 = Nat.log 2 x := by
  have h := Nat.log_div_base 2 x
  have h1 : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by omega) (by simpa using hx)
  omega

private lemma nat_clog_two_le_log_succ (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 (n + 1) + 1 := by
  by_cases h0 : n ≤ 1
  · interval_cases n <;> simp
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1)
    omega

private lemma nat_land_div_two (x y : ℕ) :
    (x &&& y) = (if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0) + 2 * ((x / 2) &&& (y / 2)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [hx, hy, Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
    have h2 : ∀ (b m : ℕ), b ≤ 1 → (b + 2 * m).testBit (k + 1) = m.testBit k := by
      intro b m hb
      rw [Nat.testBit_succ]
      have hdiv : (b + 2 * m) / 2 = m := by omega
      rw [hdiv]
    rw [h2 _ _ (by split_ifs <;> omega), Nat.testBit_and]

/-- `fMul dst a b`: exact mod `2^w` multiplication in `O(log(a+1)+1)` steps. -/
private def fMulLoop (L : ℕ) : List RAMInstr :=
  [ .branchLt 4 0 (L + 2),
    .branchLt 4 3 (L + 10),
    .shr 5 0 3,
    .shl 5 5 3,
    .sub 5 0 5,
    .branchLt 5 3 (L + 7),
    .add 2 2 1,
    .shr 0 0 3,
    .add 1 1 1,
    .branchLt 4 3 L ]

private def fMul (dst a b : ℕ) : Frag where
  len := 22
  emit := fun base =>
    emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
    [.loadImm 2 0, .loadImm 3 1, .loadImm 4 0] ++
    fMulLoop (base + 9) ++
    emitStoreVar 6 2 dst
  len_eq := fun _ => rfl

private lemma detExec_fMulLoop {w memBound L : ℕ} {prog : RAMProgram}
    (hw : 1 ≤ w) (hcode : RawCodeAt prog L (fMulLoop L)) :
    ∀ (x : ℕ), x < 2 ^ w →
      ∀ (y acc : ℕ) (st : RAMState w),
        st.halted = false → st.pc = L →
        st.regs 0 = BitVec.ofNat w x →
        st.regs 1 = BitVec.ofNat w y →
        st.regs 2 = BitVec.ofNat w acc →
        st.regs 3 = BitVec.ofNat w 1 →
        st.regs 4 = BitVec.ofNat w 0 →
        ∃ (k : ℕ) (st₁ : RAMState w),
          k ≤ (if x = 0 then 2 else 9 * (Nat.log 2 x + 1) + 2) ∧
          DetExec prog memBound k st st₁ ∧
          st₁.halted = false ∧ st₁.pc = L + 10 ∧
          st₁.regs 2 = BitVec.ofNat w (acc + x * y) ∧
          st₁.regs 7 = st.regs 7 ∧ st₁.mem = st.mem := by
  have h1w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have h01 : (BitVec.ofNat w 0).toNat < (BitVec.ofNat w 1).toNat := by
    rw [bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt h1w]; omega
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx y acc st hh hpc hr0 hr1 hr2 hr3 hr4
    have hc : ∀ i (hi : i < 10), prog[L + i]? = some ((fMulLoop L)[i]'(by simpa [fMulLoop] using hi)) :=
      fun i hi => hcode i (by simpa [fMulLoop] using hi)
    by_cases hx0 : x = 0
    · subst hx0
      have d0 := detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fMulLoop] using hc 0 (by omega))
      have hnt : ¬((st.regs 4).toNat < (st.regs 0).toNat) := by
        rw [hr4, hr0, bv_toNat_ofNat_lt (Nat.two_pow_pos w)]; omega
      let st1 : RAMState w := { st with pc := L + 1 }
      have d0' : DetExec prog memBound 1 st st1 :=
        detExec_eq_right d0 (ramState_ext (by dsimp [st1]; rw [if_neg hnt, hpc]) rfl rfl rfl rfl)
      have d1 := detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fMulLoop] using hc 1 (by omega))
      let st2 : RAMState w := { st with pc := L + 10 }
      have d1' : DetExec prog memBound 1 st1 st2 :=
        detExec_eq_right d1 (ramState_ext (by dsimp [st1, st2]; rw [if_pos (by rw [hr4, hr3]; exact h01)]) rfl rfl rfl rfl)
      exact ⟨2, st2, by simp, detExec_trans d0' d1', hh, rfl, by simpa [st2] using hr2, rfl, rfl⟩
    · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
      have d0 := detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fMulLoop] using hc 0 (by omega))
      have htk : (st.regs 4).toNat < (st.regs 0).toNat := by
        rw [hr4, hr0, bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt hx]; exact hpos
      let st2 : RAMState w := { st with pc := L + 2 }
      have d0' : DetExec prog memBound 1 st st2 :=
        detExec_eq_right d0 (ramState_ext (by dsimp [st2]; rw [if_pos htk]) rfl rfl rfl rfl)
      -- L+2: shr 5 0 3
      let r2 := Function.update st.regs 5 (BitVec.ofNat w x >>> 1)
      let st3 : RAMState w := { st with pc := L + 3, regs := r2 }
      have d2 := detExec_shr (memBound := memBound) (st := st2) (d := 5) (a := 0) (b := 3)
        hh (by simpa [st2, fMulLoop] using hc 2 (by omega))
      have d2' : DetExec prog memBound 1 st2 st3 :=
        detExec_eq_right d2 (ramState_ext rfl (by dsimp [st2, st3, r2]; rw [hr0, hr3, bv_toNat_ofNat_lt h1w]) rfl rfl rfl)
      -- L+3: shl 5 5 3
      let r3 := Function.update r2 5 ((BitVec.ofNat w x >>> 1) <<< 1)
      let st4 : RAMState w := { st with pc := L + 4, regs := r3 }
      have d3 := detExec_shl (memBound := memBound) (st := st3) (d := 5) (a := 5) (b := 3)
        hh (by simpa [st3, fMulLoop] using hc 3 (by omega))
      have d3' : DetExec prog memBound 1 st3 st4 :=
        detExec_eq_right d3 (ramState_ext rfl (by dsimp [st3, st4, r3, r2]; rw [Function.update_self, Function.update_of_ne (by decide), hr3, bv_toNat_ofNat_lt h1w]) rfl rfl rfl)
      -- L+4: sub 5 0 5 -> x % 2
      let r4 := Function.update r3 5 (BitVec.ofNat w (x % 2))
      let st5 : RAMState w := { st with pc := L + 5, regs := r4 }
      have d4 := detExec_sub (memBound := memBound) (st := st4) (d := 5) (a := 0) (b := 5)
        hh (by simpa [st4, fMulLoop] using hc 4 (by omega))
      have hsub : r3 0 - r3 5 = BitVec.ofNat w (x % 2) := by
        dsimp only [r3, r2]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr0, Function.update_self]
        exact bv_mod_two_sub hx
      have d4' : DetExec prog memBound 1 st4 st5 :=
        detExec_eq_right d4 (ramState_ext rfl (by dsimp [st4, st5, r4]; rw [hsub]) rfl rfl rfl)
      -- L+5..L+6: conditional add 2 2 1
      let acc' := acc + (x % 2) * y
      have hstep57 : ∃ (k57 : ℕ) (r7 : Fin 8 → BitVec w),
          k57 ≤ 2 ∧
          DetExec prog memBound k57 st5 { st with pc := L + 7, regs := r7 } ∧
          r7 0 = BitVec.ofNat w x ∧ r7 1 = BitVec.ofNat w y ∧ r7 2 = BitVec.ofNat w acc' ∧
          r7 3 = BitVec.ofNat w 1 ∧ r7 4 = BitVec.ofNat w 0 ∧ r7 7 = st.regs 7 := by
        have d5 := detExec_branchLt (memBound := memBound) (st := st5) hh (by simpa [st5, fMulLoop] using hc 5 (by omega))
        rcases Nat.mod_two_eq_zero_or_one x with hmod0 | hmod1
        · have hlt5 : (st5.regs 5).toNat < (st5.regs 3).toNat := by
            simp only [st5, r4, r3, r2, Function.update_self, Function.update_of_ne (by decide : (3 : Fin 8) ≠ 5), hr3, hmod0]
            exact h01
          refine ⟨1, r4, by omega, detExec_eq_right d5 (ramState_ext (by dsimp [st5]; rw [if_pos hlt5]) rfl rfl rfl rfl),
            by simp [r4, r3, r2, hr0], by simp [r4, r3, r2, hr1], by simp [r4, r3, r2, hr2, acc', hmod0],
            by simp [r4, r3, r2, hr3], by simp [r4, r3, r2, hr4], by simp [r4, r3, r2]⟩
        · have hge5 : ¬((st5.regs 5).toNat < (st5.regs 3).toNat) := by
            simp only [st5, r4, r3, r2, Function.update_self, Function.update_of_ne (by decide : (3 : Fin 8) ≠ 5), hr3, hmod1]
            exact Nat.lt_irrefl _
          let st6 : RAMState w := { st with pc := L + 6, regs := r4 }
          have d5' : DetExec prog memBound 1 st5 st6 :=
            detExec_eq_right d5 (ramState_ext (by dsimp [st5, st6]; rw [if_neg hge5]) rfl rfl rfl rfl)
          have d6 := detExec_add (memBound := memBound) (st := st6) (d := 2) (a := 2) (b := 1)
            hh (by simpa [st6, fMulLoop] using hc 6 (by omega))
          let r6 := Function.update r4 2 (BitVec.ofNat w acc')
          have hadd2 : r4 2 + r4 1 = BitVec.ofNat w acc' := by
            simp only [r4, r3, r2, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 5),
              Function.update_of_ne (by decide : (1 : Fin 8) ≠ 5), hr2, hr1, bv_add_ofNat, acc', hmod1, one_mul]
          have d6' : DetExec prog memBound 1 st6 { st with pc := L + 7, regs := r6 } :=
            detExec_eq_right d6 (ramState_ext rfl (by dsimp [st6, r6]; rw [hadd2]) rfl rfl rfl)
          exact ⟨2, r6, le_rfl, detExec_trans d5' d6',
            by simp [r6, r4, r3, r2, hr0], by simp [r6, r4, r3, r2, hr1], by simp [r6],
            by simp [r6, r4, r3, r2, hr3], by simp [r6, r4, r3, r2, hr4], by simp [r6, r4, r3, r2]⟩
      rcases hstep57 with ⟨k57, r7, hk57, d57, h70, h71, h72, h73, h74, h77⟩
      -- L+7: shr 0 0 3, L+8: add 1 1 1, L+9: branchLt 4 3 L
      let st7 : RAMState w := { st with pc := L + 7, regs := r7 }
      let r8 := Function.update r7 0 (BitVec.ofNat w (x / 2))
      let st8 : RAMState w := { st with pc := L + 8, regs := r8 }
      have d7 := detExec_shr (memBound := memBound) (st := st7) (d := 0) (a := 0) (b := 3)
        hh (by simpa [st7, fMulLoop] using hc 7 (by omega))
      have d7' : DetExec prog memBound 1 st7 st8 :=
        detExec_eq_right d7 (ramState_ext rfl (by
          dsimp [st7, st8, r8]; rw [h70, h73, bv_toNat_ofNat_lt h1w, bv_shr_ofNat hx, Nat.shiftRight_eq_div_pow]) rfl rfl rfl)
      let r9 := Function.update r8 1 (BitVec.ofNat w (2 * y))
      let st9 : RAMState w := { st with pc := L + 9, regs := r9 }
      have d8 := detExec_add (memBound := memBound) (st := st8) (d := 1) (a := 1) (b := 1)
        hh (by simpa [st8, fMulLoop] using hc 8 (by omega))
      have d8' : DetExec prog memBound 1 st8 st9 :=
        detExec_eq_right d8 (ramState_ext rfl (by
          dsimp [st8, st9, r9, r8]; rw [Function.update_of_ne (by decide), h71, bv_add_ofNat, two_mul]) rfl rfl rfl)
      let stNext : RAMState w := { st with pc := L, regs := r9 }
      have d9 := detExec_branchLt (memBound := memBound) (st := st9) hh (by simpa [st9, fMulLoop] using hc 9 (by omega))
      have htk9 : (st9.regs 4).toNat < (st9.regs 3).toNat := by
        simp only [st9, r9, r8, Function.update_of_ne (by decide : (4 : Fin 8) ≠ 1),
          Function.update_of_ne (by decide : (4 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 8) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 8) ≠ 0), h74, h73]
        exact h01
      have d9' : DetExec prog memBound 1 st9 stNext :=
        detExec_eq_right d9 (ramState_ext (by dsimp [st9, stNext]; rw [if_pos htk9]) rfl rfl rfl rfl)
      have hiter := detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d2') d3') d4') d57) d7') d8') d9'
      obtain ⟨kRec, stEnd, hkRec, dRec, hhE, hpcE, hr2E, hr7E, hmemE⟩ :=
        ih (x / 2) (Nat.div_lt_self hpos (by omega)) (Nat.lt_of_le_of_lt (Nat.div_le_self x 2) hx)
          (2 * y) acc' stNext hh rfl
          (by simp [stNext, r9, r8]) (by simp [stNext, r9])
          (by simp [stNext, r9, r8, h72]) (by simp [stNext, r9, r8, h73]) (by simp [stNext, r9, r8, h74])
      have hstepBnd : 1 + 1 + 1 + 1 + k57 + 1 + 1 + 1 + kRec ≤
          (if x = 0 then 2 else 9 * (Nat.log 2 x + 1) + 2) := by
        rw [if_neg hx0]
        by_cases hx1 : x = 1
        · subst hx1
          have h0 : 1 / 2 = 0 := by omega
          rw [h0, if_pos rfl] at hkRec
          omega
        · have hx2 : 2 ≤ x := by omega
          have hne0 : x / 2 ≠ 0 := by omega
          rw [if_neg hne0] at hkRec
          have hlog := nat_log_two_div_two_succ hx2
          omega
      have hmulEq : acc' + x / 2 * (2 * y) = acc + x * y := by
        dsimp only [acc']
        have hdiv : x = x % 2 + 2 * (x / 2) := by omega
        calc acc + x % 2 * y + x / 2 * (2 * y)
            = acc + (x % 2 + 2 * (x / 2)) * y := by ring
          _ = acc + x * y := by rw [← hdiv]
      exact ⟨_, stEnd, hstepBnd, detExec_trans hiter dRec, hhE, hpcE, by rwa [hmulEq] at hr2E,
        hr7E.trans (by simp [stNext, r9, r8, h77]), hmemE⟩

private lemma spec_fMul {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fMul dst a b) w FP memBound mem₀ (30 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
      (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) * mem₀ (FP + b)) % 2 ^ w)) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases heq : i = FP + dst
    · subst heq; simp [Nat.mod_lt _ (Nat.two_pow_pos w)]
    · rw [Function.update_of_ne heq]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fMul dst a b)).mp hcode
    dsimp only [fMul] at hraw
    have h0123 := rawCodeAt_append_left hraw
    have h4 := rawCodeAt_append_right hraw
    have h012 := rawCodeAt_append_left h0123
    have h3 := rawCodeAt_append_right h0123
    have h01 := rawCodeAt_append_left h012
    have h2 := rawCodeAt_append_right h012
    have d0 := detExec_loadVar (rawCodeAt_append_left h01) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right h01)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with pc := base + 6
                 regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have h20 := h2 0 (by simp); have h21 := h2 1 (by simp); have h22 := h2 2 (by simp)
    simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h20 h21 h22
    have d2a := detExec_loadImm (memBound := memBound) (st := st2) (d := 2) (val := 0) hh (by simpa [st2] using h20)
    let st2a : RAMState w := { st2 with pc := base + 7, regs := Function.update st2.regs 2 (BitVec.ofNat w 0) }
    have d2b := detExec_loadImm (memBound := memBound) (st := st2a) (d := 3) (val := 1) hh (by simpa [st2a] using h21)
    let st2b : RAMState w := { st2a with pc := base + 8, regs := Function.update st2a.regs 3 (BitVec.ofNat w 1) }
    have d2c := detExec_loadImm (memBound := memBound) (st := st2b) (d := 4) (val := 0) hh (by simpa [st2b] using h22)
    let stL : RAMState w := { st2b with pc := base + 9, regs := Function.update st2b.regs 4 (BitVec.ofNat w 0) }
    have d2 : DetExec prog memBound 3 st2 stL :=
      detExec_trans (detExec_trans (detExec_eq_right d2a (ramState_ext rfl rfl rfl rfl rfl))
        (detExec_eq_right d2b (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right d2c (ramState_ext rfl rfl rfl rfl rfl))
    have h3' : RawCodeAt prog (base + 9) (fMulLoop (base + 9)) := by
      simpa [emitLoadVar] using h3
    obtain ⟨kL, stE, hkL, dL, hhE, hpcE, hr2E, hr7E, hmemE⟩ :=
      detExec_fMulLoop hw h3' (mem₀ (FP + a)) (hMem₀ _ ha) (mem₀ (FP + b)) 0 stL hh rfl
        (by simp [stL, st2b, st2a, st2, st1, hmem0 _ ha])
        (by simp [stL, st2b, st2a, st2, st1, hmem0 _ hb])
        (by simp [stL, st2b, st2a]) (by simp [stL, st2b]) (by simp [stL])
    have hr7L : stL.regs 7 = BitVec.ofNat w FP := by simp [stL, st2b, st2a, st2, st1, hr7]
    have h4' : RawCodeAt prog (base + 19) (emitStoreVar 6 2 dst) := by
      simpa [emitLoadVar, fMulLoop] using h4
    have dS := detExec_storeVar (st := stE) h4' (by decide) (by decide) hMB hdst hhE (by omega) (hr7E.trans hr7L)
    have hlogLe : Nat.log 2 (mem₀ (FP + a)) ≤ Nat.log 2 (mem₀ (FP + a) + 1) :=
      Nat.log_mono_right (Nat.le_succ _)
    have hkTot : 3 + 3 + 3 + kL + 3 ≤ 30 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2) := by
      split_ifs at hkL <;> omega
    refine ⟨3 + 3 + 3 + kL + 3, _, hkTot,
      detExec_trans (detExec_trans (detExec_trans (detExec_trans d0 d1') d2) dL) dS,
      hhE, by dsimp [fMul], by simp [hr7E, hr7L], fun i hi => ?_⟩
    by_cases heq : i = FP + dst
    · subst heq; dsimp only; rw [Function.update_self, Function.update_self, hr2E, Nat.zero_add]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    · dsimp only; rw [Function.update_of_ne heq, Function.update_of_ne heq, hmemE]; exact hmem0 i hi

/-- `fAnd dst a b`: bitwise AND in `O(log(a+1)+1)` steps. -/
private def fAndLoop (L : ℕ) : List RAMInstr :=
  [ .branchLt 4 0 (L + 2),
    .branchLt 4 5 (L + 15),
    .shr 6 0 5,
    .shl 6 6 5,
    .sub 6 0 6,
    .branchLt 6 5 (L + 11),
    .shr 6 1 5,
    .shl 6 6 5,
    .sub 6 1 6,
    .branchLt 6 5 (L + 11),
    .add 2 2 3,
    .shr 0 0 5,
    .shr 1 1 5,
    .add 3 3 3,
    .branchLt 4 5 L ]

private def fAnd (dst a b : ℕ) : Frag where
  len := 28
  emit := fun base =>
    emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
    [.loadImm 2 0, .loadImm 3 1, .loadImm 4 0, .loadImm 5 1] ++
    fAndLoop (base + 10) ++
    emitStoreVar 6 2 dst
  len_eq := fun _ => rfl

private lemma detExec_fAndLoop {w memBound L : ℕ} {prog : RAMProgram}
    (hw : 1 ≤ w) (hcode : RawCodeAt prog L (fAndLoop L)) :
    ∀ (x : ℕ), x < 2 ^ w →
      ∀ (y : ℕ), y < 2 ^ w →
      ∀ (acc m : ℕ) (st : RAMState w),
        st.halted = false → st.pc = L →
        st.regs 0 = BitVec.ofNat w x →
        st.regs 1 = BitVec.ofNat w y →
        st.regs 2 = BitVec.ofNat w acc →
        st.regs 3 = BitVec.ofNat w m →
        st.regs 4 = BitVec.ofNat w 0 →
        st.regs 5 = BitVec.ofNat w 1 →
        ∃ (k : ℕ) (st₁ : RAMState w),
          k ≤ (if x = 0 then 2 else 14 * (Nat.log 2 x + 1) + 2) ∧
          DetExec prog memBound k st st₁ ∧
          st₁.halted = false ∧ st₁.pc = L + 15 ∧
          st₁.regs 2 = BitVec.ofNat w (acc + (x &&& y) * m) ∧
          st₁.regs 7 = st.regs 7 ∧ st₁.mem = st.mem := by
  have h1w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have h01 : (BitVec.ofNat w 0).toNat < (BitVec.ofNat w 1).toNat := by
    rw [bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt h1w]; omega
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx y hy acc m st hh hpc hr0 hr1 hr2 hr3 hr4 hr5
    have hc : ∀ i (hi : i < 15), prog[L + i]? = some ((fAndLoop L)[i]'(by simpa [fAndLoop] using hi)) :=
      fun i hi => hcode i (by simpa [fAndLoop] using hi)
    by_cases hx0 : x = 0
    · subst hx0
      have d0 := detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fAndLoop] using hc 0 (by omega))
      have hnt : ¬((st.regs 4).toNat < (st.regs 0).toNat) := by
        rw [hr4, hr0, bv_toNat_ofNat_lt (Nat.two_pow_pos w)]; omega
      let st1 : RAMState w := { st with pc := L + 1 }
      have d0' : DetExec prog memBound 1 st st1 :=
        detExec_eq_right d0 (ramState_ext (by dsimp [st1]; rw [if_neg hnt, hpc]) rfl rfl rfl rfl)
      have d1 := detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fAndLoop] using hc 1 (by omega))
      let st2 : RAMState w := { st with pc := L + 15 }
      have d1' : DetExec prog memBound 1 st1 st2 :=
        detExec_eq_right d1 (ramState_ext (by dsimp [st1, st2]; rw [if_pos (by rw [hr4, hr5]; exact h01)]) rfl rfl rfl rfl)
      exact ⟨2, st2, by simp, detExec_trans d0' d1', hh, rfl, by simpa [st2] using hr2, rfl, rfl⟩
    · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
      have d0 := detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fAndLoop] using hc 0 (by omega))
      have htk : (st.regs 4).toNat < (st.regs 0).toNat := by
        rw [hr4, hr0, bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt hx]; exact hpos
      let st2 : RAMState w := { st with pc := L + 2 }
      have d0' : DetExec prog memBound 1 st st2 :=
        detExec_eq_right d0 (ramState_ext (by dsimp [st2]; rw [if_pos htk]) rfl rfl rfl rfl)
      -- L+2..L+4: r6 = x % 2
      let r2 := Function.update st.regs 6 (BitVec.ofNat w x >>> 1)
      let st3 : RAMState w := { st with pc := L + 3, regs := r2 }
      have d2' : DetExec prog memBound 1 st2 st3 :=
        detExec_eq_right (detExec_shr (memBound := memBound) (st := st2) (d := 6) (a := 0) (b := 5)
          hh (by simpa [st2, fAndLoop] using hc 2 (by omega)))
          (ramState_ext rfl (by dsimp [st2, st3, r2]; rw [hr0, hr5, bv_toNat_ofNat_lt h1w]) rfl rfl rfl)
      let r3 := Function.update r2 6 ((BitVec.ofNat w x >>> 1) <<< 1)
      let st4 : RAMState w := { st with pc := L + 4, regs := r3 }
      have d3' : DetExec prog memBound 1 st3 st4 :=
        detExec_eq_right (detExec_shl (memBound := memBound) (st := st3) (d := 6) (a := 6) (b := 5)
          hh (by simpa [st3, fAndLoop] using hc 3 (by omega)))
          (ramState_ext rfl (by dsimp [st3, st4, r3, r2]; rw [Function.update_self, Function.update_of_ne (by decide), hr5, bv_toNat_ofNat_lt h1w]) rfl rfl rfl)
      let r4 := Function.update r3 6 (BitVec.ofNat w (x % 2))
      let st5 : RAMState w := { st with pc := L + 5, regs := r4 }
      have hsubX : r3 0 - r3 6 = BitVec.ofNat w (x % 2) := by
        dsimp only [r3, r2]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr0, Function.update_self]
        exact bv_mod_two_sub hx
      have d4' : DetExec prog memBound 1 st4 st5 :=
        detExec_eq_right (detExec_sub (memBound := memBound) (st := st4) (d := 6) (a := 0) (b := 6)
          hh (by simpa [st4, fAndLoop] using hc 4 (by omega)))
          (ramState_ext rfl (by dsimp [st4, st5, r4]; rw [hsubX]) rfl rfl rfl)
      let acc' := acc + (if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0) * m
      have hstep511 : ∃ (k511 : ℕ) (r11 : Fin 8 → BitVec w),
          k511 ≤ 6 ∧
          DetExec prog memBound k511 st5 { st with pc := L + 11, regs := r11 } ∧
          r11 0 = BitVec.ofNat w x ∧ r11 1 = BitVec.ofNat w y ∧ r11 2 = BitVec.ofNat w acc' ∧
          r11 3 = BitVec.ofNat w m ∧ r11 4 = BitVec.ofNat w 0 ∧ r11 5 = BitVec.ofNat w 1 ∧
          r11 7 = st.regs 7 := by
        have d5 := detExec_branchLt (memBound := memBound) (st := st5) hh (by simpa [st5, fAndLoop] using hc 5 (by omega))
        rcases Nat.mod_two_eq_zero_or_one x with hxm | hxm
        · have hlt5 : (st5.regs 6).toNat < (st5.regs 5).toNat := by
            simp only [st5, r4, r3, r2, Function.update_self, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6), hr5, hxm]; exact h01
          refine ⟨1, r4, by omega, detExec_eq_right d5 (ramState_ext (by dsimp [st5]; rw [if_pos hlt5]) rfl rfl rfl rfl),
            by simp [r4, r3, r2, hr0], by simp [r4, r3, r2, hr1], by simp [r4, r3, r2, hr2, acc', hxm],
            by simp [r4, r3, r2, hr3], by simp [r4, r3, r2, hr4], by simp [r4, r3, r2, hr5], by simp [r4, r3, r2]⟩
        · have hge5 : ¬((st5.regs 6).toNat < (st5.regs 5).toNat) := by
            simp only [st5, r4, r3, r2, Function.update_self, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6), hr5, hxm]
            exact Nat.lt_irrefl _
          let st6 : RAMState w := { st with pc := L + 6, regs := r4 }
          have d5' : DetExec prog memBound 1 st5 st6 :=
            detExec_eq_right d5 (ramState_ext (by dsimp [st5, st6]; rw [if_neg hge5]) rfl rfl rfl rfl)
          let r6 := Function.update r4 6 (BitVec.ofNat w y >>> 1)
          let st7 : RAMState w := { st with pc := L + 7, regs := r6 }
          have d6' : DetExec prog memBound 1 st6 st7 :=
            detExec_eq_right (detExec_shr (memBound := memBound) (st := st6) (d := 6) (a := 1) (b := 5)
              hh (by simpa [st6, fAndLoop] using hc 6 (by omega)))
              (ramState_ext rfl (by dsimp [st6, st7, r6, r4, r3, r2]; simp [hr1, hr5, bv_toNat_ofNat_lt h1w]) rfl rfl rfl)
          let r7 := Function.update r6 6 ((BitVec.ofNat w y >>> 1) <<< 1)
          let st8 : RAMState w := { st with pc := L + 8, regs := r7 }
          have d7' : DetExec prog memBound 1 st7 st8 :=
            detExec_eq_right (detExec_shl (memBound := memBound) (st := st7) (d := 6) (a := 6) (b := 5)
              hh (by simpa [st7, fAndLoop] using hc 7 (by omega)))
              (ramState_ext rfl (by dsimp [st7, st8, r7, r6, r4, r3, r2]; simp [hr5, bv_toNat_ofNat_lt h1w]) rfl rfl rfl)
          let r8 := Function.update r7 6 (BitVec.ofNat w (y % 2))
          let st9 : RAMState w := { st with pc := L + 9, regs := r8 }
          have hsubY : r7 1 - r7 6 = BitVec.ofNat w (y % 2) := by
            have h71 : r7 1 = BitVec.ofNat w y := by simp [r7, r6, r4, r3, r2, hr1]
            have h76 : r7 6 = (BitVec.ofNat w y >>> 1) <<< 1 := by simp [r7]
            rw [h71, h76]; exact bv_mod_two_sub hy
          have d8' : DetExec prog memBound 1 st8 st9 :=
            detExec_eq_right (detExec_sub (memBound := memBound) (st := st8) (d := 6) (a := 1) (b := 6)
              hh (by simpa [st8, fAndLoop] using hc 8 (by omega)))
              (ramState_ext rfl (by dsimp [st8, st9, r8]; rw [hsubY]) rfl rfl rfl)
          have d9 := detExec_branchLt (memBound := memBound) (st := st9) hh (by simpa [st9, fAndLoop] using hc 9 (by omega))
          have d59 := detExec_trans (detExec_trans (detExec_trans d5' d6') d7') d8'
          rcases Nat.mod_two_eq_zero_or_one y with hym | hym
          · have hlt9 : (st9.regs 6).toNat < (st9.regs 5).toNat := by
              have h95 : st9.regs 5 = BitVec.ofNat w 1 := by simp [st9, r8, r7, r6, r4, r3, r2, hr5]
              have h96 : st9.regs 6 = BitVec.ofNat w 0 := by simp [st9, r8, hym]
              rw [h95, h96]; exact h01
            have d9' : DetExec prog memBound 1 st9 { st with pc := L + 11, regs := r8 } :=
              detExec_eq_right d9 (ramState_ext (by dsimp [st9]; rw [if_pos hlt9]) rfl rfl rfl rfl)
            refine ⟨5, r8, by omega, detExec_trans d59 d9',
              by simp [r8, r7, r6, r4, r3, r2, hr0], by simp [r8, r7, r6, r4, r3, r2, hr1],
              by simp [r8, r7, r6, r4, r3, r2, hr2, acc', hym],
              by simp [r8, r7, r6, r4, r3, r2, hr3], by simp [r8, r7, r6, r4, r3, r2, hr4],
              by simp [r8, r7, r6, r4, r3, r2, hr5], by simp [r8, r7, r6, r4, r3, r2]⟩
          · have hge9 : ¬((st9.regs 6).toNat < (st9.regs 5).toNat) := by
              have h95 : st9.regs 5 = BitVec.ofNat w 1 := by simp [st9, r8, r7, r6, r4, r3, r2, hr5]
              have h96 : st9.regs 6 = BitVec.ofNat w 1 := by simp [st9, r8, hym]
              rw [h95, h96]; exact Nat.lt_irrefl _
            let st10 : RAMState w := { st with pc := L + 10, regs := r8 }
            have d9' : DetExec prog memBound 1 st9 st10 :=
              detExec_eq_right d9 (ramState_ext (by dsimp [st9, st10]; rw [if_neg hge9]) rfl rfl rfl rfl)
            let r10 := Function.update r8 2 (BitVec.ofNat w acc')
            have hadd2 : r8 2 + r8 3 = BitVec.ofNat w acc' := by
              have h82 : r8 2 = BitVec.ofNat w acc := by simp [r8, r7, r6, r4, r3, r2, hr2]
              have h83 : r8 3 = BitVec.ofNat w m := by simp [r8, r7, r6, r4, r3, r2, hr3]
              rw [h82, h83, bv_add_ofNat]; simp [acc', hxm, hym]
            have d10' : DetExec prog memBound 1 st10 { st with pc := L + 11, regs := r10 } :=
              detExec_eq_right (detExec_add (memBound := memBound) (st := st10) (d := 2) (a := 2) (b := 3)
                hh (by simpa [st10, fAndLoop] using hc 10 (by omega)))
                (ramState_ext rfl (by dsimp [st10, r10]; rw [hadd2]) rfl rfl rfl)
            refine ⟨6, r10, le_rfl, detExec_trans (detExec_trans d59 d9') d10',
              by simp [r10, r8, r7, r6, r4, r3, r2, hr0], by simp [r10, r8, r7, r6, r4, r3, r2, hr1],
              by simp [r10], by simp [r10, r8, r7, r6, r4, r3, r2, hr3],
              by simp [r10, r8, r7, r6, r4, r3, r2, hr4], by simp [r10, r8, r7, r6, r4, r3, r2, hr5],
              by simp [r10, r8, r7, r6, r4, r3, r2]⟩
      rcases hstep511 with ⟨k511, r11, hk511, d511, h110, h111, h112, h113, h114, h115, h117⟩
      let st11 : RAMState w := { st with pc := L + 11, regs := r11 }
      let r12 := Function.update r11 0 (BitVec.ofNat w (x / 2))
      let st12 : RAMState w := { st with pc := L + 12, regs := r12 }
      have d11' : DetExec prog memBound 1 st11 st12 :=
        detExec_eq_right (detExec_shr (memBound := memBound) (st := st11) (d := 0) (a := 0) (b := 5)
          hh (by simpa [st11, fAndLoop] using hc 11 (by omega)))
          (ramState_ext rfl (by dsimp [st11, st12, r12]; rw [h110, h115, bv_toNat_ofNat_lt h1w, bv_shr_ofNat hx, Nat.shiftRight_eq_div_pow]) rfl rfl rfl)
      let r13 := Function.update r12 1 (BitVec.ofNat w (y / 2))
      let st13 : RAMState w := { st with pc := L + 13, regs := r13 }
      have d12' : DetExec prog memBound 1 st12 st13 :=
        detExec_eq_right (detExec_shr (memBound := memBound) (st := st12) (d := 1) (a := 1) (b := 5)
          hh (by simpa [st12, fAndLoop] using hc 12 (by omega)))
          (ramState_ext rfl (by dsimp [st12, st13, r13, r12]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h111, h115, bv_toNat_ofNat_lt h1w, bv_shr_ofNat hy, Nat.shiftRight_eq_div_pow]) rfl rfl rfl)
      let r14 := Function.update r13 3 (BitVec.ofNat w (2 * m))
      let st14 : RAMState w := { st with pc := L + 14, regs := r14 }
      have d13' : DetExec prog memBound 1 st13 st14 :=
        detExec_eq_right (detExec_add (memBound := memBound) (st := st13) (d := 3) (a := 3) (b := 3)
          hh (by simpa [st13, fAndLoop] using hc 13 (by omega)))
          (ramState_ext rfl (by dsimp [st13, st14, r14, r13, r12]; simp [h113, bv_add_ofNat, two_mul]) rfl rfl rfl)
      let stNext : RAMState w := { st with pc := L, regs := r14 }
      have htk14 : (st14.regs 4).toNat < (st14.regs 5).toNat := by
        have h144 : st14.regs 4 = BitVec.ofNat w 0 := by simp [st14, r14, r13, r12, h114]
        have h145 : st14.regs 5 = BitVec.ofNat w 1 := by simp [st14, r14, r13, r12, h115]
        rw [h144, h145]; exact h01
      have d14' : DetExec prog memBound 1 st14 stNext :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st14) hh (by simpa [st14, fAndLoop] using hc 14 (by omega)))
          (ramState_ext (by dsimp [st14, stNext]; rw [if_pos htk14]) rfl rfl rfl rfl)
      have hiter := detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d2') d3') d4') d511) d11') d12') d13') d14'
      obtain ⟨kRec, stEnd, hkRec, dRec, hhE, hpcE, hr2E, hr7E, hmemE⟩ :=
        ih (x / 2) (Nat.div_lt_self hpos (by omega)) (Nat.lt_of_le_of_lt (Nat.div_le_self x 2) hx)
          (y / 2) (Nat.lt_of_le_of_lt (Nat.div_le_self y 2) hy) acc' (2 * m) stNext hh rfl
          (by simp [stNext, r14, r13, r12]) (by simp [stNext, r14, r13])
          (by simp [stNext, r14, r13, r12, h112]) (by simp [stNext, r14])
          (by simp [stNext, r14, r13, r12, h114]) (by simp [stNext, r14, r13, r12, h115])
      have hstepBnd : 1 + 1 + 1 + 1 + k511 + 1 + 1 + 1 + 1 + kRec ≤
          (if x = 0 then 2 else 14 * (Nat.log 2 x + 1) + 2) := by
        rw [if_neg hx0]
        by_cases hx1 : x = 1
        · subst hx1; have h0 : 1 / 2 = 0 := by omega
          rw [h0, if_pos rfl] at hkRec; omega
        · have hx2 : 2 ≤ x := by omega
          have hne0 : x / 2 ≠ 0 := by omega
          rw [if_neg hne0] at hkRec
          have hlog := nat_log_two_div_two_succ hx2; omega
      have handEq : acc' + (x / 2 &&& y / 2) * (2 * m) = acc + (x &&& y) * m := by
        dsimp only [acc']
        rw [nat_land_div_two x y]; ring
      exact ⟨_, stEnd, hstepBnd, detExec_trans hiter dRec, hhE, hpcE, by rwa [handEq] at hr2E,
        hr7E.trans (by simp [stNext, r14, r13, r12, h117]), hmemE⟩

private lemma spec_fAnd {dst a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fAnd dst a b) w FP memBound mem₀ (35 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
      (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) &&& mem₀ (FP + b))) := by
  have hand_lt : (mem₀ (FP + a) &&& mem₀ (FP + b)) < 2 ^ w :=
    Nat.lt_of_le_of_lt Nat.and_le_left (hMem₀ _ ha)
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases heq : i = FP + dst
    · subst heq; simp [hand_lt]
    · rw [Function.update_of_ne heq]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fAnd dst a b)).mp hcode
    dsimp only [fAnd] at hraw
    have h0123 := rawCodeAt_append_left hraw
    have h4 := rawCodeAt_append_right hraw
    have h012 := rawCodeAt_append_left h0123
    have h3 := rawCodeAt_append_right h0123
    have h01 := rawCodeAt_append_left h012
    have h2 := rawCodeAt_append_right h012
    have d0 := detExec_loadVar (rawCodeAt_append_left h01) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right h01)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with pc := base + 6
                 regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have h20 := h2 0 (by simp); have h21 := h2 1 (by simp); have h22 := h2 2 (by simp); have h23 := h2 3 (by simp)
    simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h20 h21 h22 h23
    let st2a : RAMState w := { st2 with pc := base + 7, regs := Function.update st2.regs 2 (BitVec.ofNat w 0) }
    let st2b : RAMState w := { st2a with pc := base + 8, regs := Function.update st2a.regs 3 (BitVec.ofNat w 1) }
    let st2c : RAMState w := { st2b with pc := base + 9, regs := Function.update st2b.regs 4 (BitVec.ofNat w 0) }
    let stL : RAMState w := { st2c with pc := base + 10, regs := Function.update st2c.regs 5 (BitVec.ofNat w 1) }
    have d2 : DetExec prog memBound 4 st2 stL :=
      detExec_trans (detExec_trans (detExec_trans
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2) (d := 2) (val := 0) hh (by simpa [st2] using h20)) (ramState_ext rfl rfl rfl rfl rfl))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2a) (d := 3) (val := 1) hh (by simpa [st2a] using h21)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2b) (d := 4) (val := 0) hh (by simpa [st2b] using h22)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2c) (d := 5) (val := 1) hh (by simpa [st2c] using h23)) (ramState_ext rfl rfl rfl rfl rfl))
    have h3' : RawCodeAt prog (base + 10) (fAndLoop (base + 10)) := by simpa [emitLoadVar] using h3
    obtain ⟨kL, stE, hkL, dL, hhE, hpcE, hr2E, hr7E, hmemE⟩ :=
      detExec_fAndLoop hw h3' (mem₀ (FP + a)) (hMem₀ _ ha) (mem₀ (FP + b)) (hMem₀ _ hb) 0 1 stL hh rfl
        (by simp [stL, st2c, st2b, st2a, st2, st1, hmem0 _ ha])
        (by simp [stL, st2c, st2b, st2a, st2, st1, hmem0 _ hb])
        (by simp [stL, st2c, st2b, st2a]) (by simp [stL, st2c, st2b]) (by simp [stL, st2c]) (by simp [stL])
    have hr7L : stL.regs 7 = BitVec.ofNat w FP := by simp [stL, st2c, st2b, st2a, st2, st1, hr7]
    have h4' : RawCodeAt prog (base + 25) (emitStoreVar 6 2 dst) := by simpa [emitLoadVar, fAndLoop] using h4
    have dS := detExec_storeVar (st := stE) h4' (by decide) (by decide) hMB hdst hhE (by omega) (hr7E.trans hr7L)
    have hlogLe : Nat.log 2 (mem₀ (FP + a)) ≤ Nat.log 2 (mem₀ (FP + a) + 1) := Nat.log_mono_right (Nat.le_succ _)
    have hkTot : 3 + 3 + 4 + kL + 3 ≤ 35 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2) := by
      split_ifs at hkL <;> omega
    refine ⟨3 + 3 + 4 + kL + 3, _, hkTot,
      detExec_trans (detExec_trans (detExec_trans (detExec_trans d0 d1') d2) dL) dS,
      hhE, by dsimp [fAnd], by simp [hr7E, hr7L], fun i hi => ?_⟩
    by_cases heq : i = FP + dst
    · subst heq; dsimp only; rw [Function.update_self, Function.update_self, hr2E]; simp
    · dsimp only; rw [Function.update_of_ne heq, Function.update_of_ne heq, hmemE]; exact hmem0 i hi

/-- `fLog2 dst a`: exact `Nat.log 2` for all `w ≥ 1` in `O(log(a+1)+1)` steps. -/
private def fLog2Loop (L : ℕ) : List RAMInstr :=
  [ .shr 5 0 2,
    .branchLt 4 5 (L + 3),
    .branchLt 4 2 (L + 6),
    .add 0 5 4,
    .add 1 1 2,
    .branchLt 4 2 L ]

private def fLog2 (dst a : ℕ) : Frag where
  len := 15
  emit := fun base =>
    emitLoadVar 6 0 a ++ [.loadImm 1 0, .loadImm 2 1, .loadImm 4 0] ++
    fLog2Loop (base + 6) ++ emitStoreVar 6 1 dst
  len_eq := fun _ => rfl

private lemma detExec_fLog2Loop {w memBound L : ℕ} {prog : RAMProgram}
    (hw : 1 ≤ w) (hcode : RawCodeAt prog L (fLog2Loop L)) :
    ∀ (x : ℕ), x < 2 ^ w →
      ∀ (ans : ℕ) (st : RAMState w),
        st.halted = false → st.pc = L →
        st.regs 0 = BitVec.ofNat w x →
        st.regs 1 = BitVec.ofNat w ans →
        st.regs 2 = BitVec.ofNat w 1 →
        st.regs 4 = BitVec.ofNat w 0 →
        ∃ (k : ℕ) (st₁ : RAMState w),
          k ≤ 5 * Nat.log 2 x + 3 ∧
          DetExec prog memBound k st st₁ ∧
          st₁.halted = false ∧ st₁.pc = L + 6 ∧
          st₁.regs 1 = BitVec.ofNat w (ans + Nat.log 2 x) ∧
          st₁.regs 7 = st.regs 7 ∧ st₁.mem = st.mem := by
  have h1w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have h01 : (BitVec.ofNat w 0).toNat < (BitVec.ofNat w 1).toNat := by
    rw [bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt h1w]; omega
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx ans st hh hpc hr0 hr1 hr2 hr4
    have hc : ∀ i (hi : i < 6), prog[L + i]? = some ((fLog2Loop L)[i]'(by simpa [fLog2Loop] using hi)) :=
      fun i hi => hcode i (by simpa [fLog2Loop] using hi)
    let r1 := Function.update st.regs 5 (BitVec.ofNat w (x / 2))
    let st1 : RAMState w := { st with pc := L + 1, regs := r1 }
    have d0' : DetExec prog memBound 1 st st1 :=
      detExec_eq_right (detExec_shr (memBound := memBound) (st := st) (d := 5) (a := 0) (b := 2)
        hh (by simpa [hpc, fLog2Loop] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st1]; omega) (by dsimp [st1, r1]; rw [hr0, hr2, bv_toNat_ofNat_lt h1w, bv_shr_ofNat hx, Nat.shiftRight_eq_div_pow]) rfl rfl rfl)
    have d1 := detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fLog2Loop] using hc 1 (by omega))
    by_cases hx2 : x < 2
    · have hdiv0 : x / 2 = 0 := by omega
      have hlog0 : Nat.log 2 x = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hx2)
      have hnt : ¬((st1.regs 4).toNat < (st1.regs 5).toNat) := by
        have h4 : st1.regs 4 = BitVec.ofNat w 0 := by simp [st1, r1, hr4]
        have h5 : st1.regs 5 = BitVec.ofNat w 0 := by simp [st1, r1, hdiv0]
        rw [h4, h5]; exact Nat.lt_irrefl _
      let st2 : RAMState w := { st with pc := L + 2, regs := r1 }
      have d1' : DetExec prog memBound 1 st1 st2 :=
        detExec_eq_right d1 (ramState_ext (by dsimp [st1, st2]; rw [if_neg hnt]) rfl rfl rfl rfl)
      let stE : RAMState w := { st with pc := L + 6, regs := r1 }
      have htk2 : (st2.regs 4).toNat < (st2.regs 2).toNat := by
        have h4 : st2.regs 4 = BitVec.ofNat w 0 := by simp [st2, r1, hr4]
        have h2 : st2.regs 2 = BitVec.ofNat w 1 := by simp [st2, r1, hr2]
        rw [h4, h2]; exact h01
      have d2' : DetExec prog memBound 1 st2 stE :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st2) hh (by simpa [st2, fLog2Loop] using hc 2 (by omega)))
          (ramState_ext (by dsimp [st2, stE]; rw [if_pos htk2]) rfl rfl rfl rfl)
      exact ⟨3, stE, by omega, detExec_trans (detExec_trans d0' d1') d2', hh, rfl,
        by simp [stE, r1, hr1, hlog0], by simp [stE, r1], rfl⟩
    · have hxge : 2 ≤ x := by omega
      have hdivpos : 0 < x / 2 := by omega
      have hdivlt : x / 2 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self x 2) hx
      have htk1 : (st1.regs 4).toNat < (st1.regs 5).toNat := by
        have h4 : st1.regs 4 = BitVec.ofNat w 0 := by simp [st1, r1, hr4]
        have h5 : st1.regs 5 = BitVec.ofNat w (x / 2) := by simp [st1, r1]
        rw [h4, h5, bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt hdivlt]; exact hdivpos
      let st3 : RAMState w := { st with pc := L + 3, regs := r1 }
      have d1' : DetExec prog memBound 1 st1 st3 :=
        detExec_eq_right d1 (ramState_ext (by dsimp [st1, st3]; rw [if_pos htk1]) rfl rfl rfl rfl)
      let r3 := Function.update r1 0 (BitVec.ofNat w (x / 2))
      let st4 : RAMState w := { st with pc := L + 4, regs := r3 }
      have d3' : DetExec prog memBound 1 st3 st4 :=
        detExec_eq_right (detExec_add (memBound := memBound) (st := st3) (d := 0) (a := 5) (b := 4)
          hh (by simpa [st3, fLog2Loop] using hc 3 (by omega)))
          (ramState_ext rfl (by dsimp [st3, st4, r3, r1]; simp [hr4]) rfl rfl rfl)
      let r4 := Function.update r3 1 (BitVec.ofNat w (ans + 1))
      let st5 : RAMState w := { st with pc := L + 5, regs := r4 }
      have d4' : DetExec prog memBound 1 st4 st5 :=
        detExec_eq_right (detExec_add (memBound := memBound) (st := st4) (d := 1) (a := 1) (b := 2)
          hh (by simpa [st4, fLog2Loop] using hc 4 (by omega)))
          (ramState_ext rfl (by dsimp [st4, st5, r4, r3, r1]; simp [hr1, hr2, bv_add_ofNat]) rfl rfl rfl)
      let stNext : RAMState w := { st with pc := L, regs := r4 }
      have htk5 : (st5.regs 4).toNat < (st5.regs 2).toNat := by
        have h4 : st5.regs 4 = BitVec.ofNat w 0 := by simp [st5, r4, r3, r1, hr4]
        have h2 : st5.regs 2 = BitVec.ofNat w 1 := by simp [st5, r4, r3, r1, hr2]
        rw [h4, h2]; exact h01
      have d5' : DetExec prog memBound 1 st5 stNext :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st5) hh (by simpa [st5, fLog2Loop] using hc 5 (by omega)))
          (ramState_ext (by dsimp [st5, stNext]; rw [if_pos htk5]) rfl rfl rfl rfl)
      have hiter := detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d1') d3') d4') d5'
      obtain ⟨kRec, stEnd, hkRec, dRec, hhE, hpcE, hr1E, hr7E, hmemE⟩ :=
        ih (x / 2) (Nat.div_lt_self (by omega) (by omega)) hdivlt (ans + 1) stNext hh rfl
          (by simp [stNext, r4, r3]) (by simp [stNext, r4])
          (by simp [stNext, r4, r3, r1, hr2]) (by simp [stNext, r4, r3, r1, hr4])
      have hlog := nat_log_two_div_two_succ hxge
      exact ⟨_, stEnd, by omega, detExec_trans hiter dRec, hhE, hpcE,
        by rwa [Nat.add_assoc, Nat.add_comm 1, hlog] at hr1E,
        hr7E.trans (by simp [stNext, r4, r3, r1]), hmemE⟩

private lemma spec_fLog2 {dst a w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fLog2 dst a) w FP memBound mem₀ (25 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
      (fun _ => Function.update mem₀ (FP + dst) (Nat.log 2 (mem₀ (FP + a)))) := by
  have hlog_lt : Nat.log 2 (mem₀ (FP + a)) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.log_le_self 2 _) (hMem₀ _ ha)
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases heq : i = FP + dst
    · subst heq; simp [hlog_lt]
    · rw [Function.update_of_ne heq]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fLog2 dst a)).mp hcode
    dsimp only [fLog2] at hraw
    have h012 := rawCodeAt_append_left hraw
    have h3 := rawCodeAt_append_right hraw
    have h01 := rawCodeAt_append_left h012
    have h2 := rawCodeAt_append_right h012
    have h0 := rawCodeAt_append_left h01
    have h1 := rawCodeAt_append_right h01
    have d0 := detExec_loadVar h0 (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have h10 := h1 0 (by simp); have h11 := h1 1 (by simp); have h12 := h1 2 (by simp)
    simp only [emitLoadVar, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h10 h11 h12
    let st1a : RAMState w := { st1 with pc := base + 4, regs := Function.update st1.regs 1 (BitVec.ofNat w 0) }
    let st1b : RAMState w := { st1a with pc := base + 5, regs := Function.update st1a.regs 2 (BitVec.ofNat w 1) }
    let stL : RAMState w := { st1b with pc := base + 6, regs := Function.update st1b.regs 4 (BitVec.ofNat w 0) }
    have d1 : DetExec prog memBound 3 st1 stL :=
      detExec_trans (detExec_trans
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1) (d := 1) (val := 0) hh (by simpa [st1] using h10)) (ramState_ext rfl rfl rfl rfl rfl))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1a) (d := 2) (val := 1) hh (by simpa [st1a] using h11)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1b) (d := 4) (val := 0) hh (by simpa [st1b] using h12)) (ramState_ext rfl rfl rfl rfl rfl))
    have h2' : RawCodeAt prog (base + 6) (fLog2Loop (base + 6)) := by simpa [emitLoadVar] using h2
    obtain ⟨kL, stE, hkL, dL, hhE, hpcE, hr1E, hr7E, hmemE⟩ :=
      detExec_fLog2Loop hw h2' (mem₀ (FP + a)) (hMem₀ _ ha) 0 stL hh rfl
        (by simp [stL, st1b, st1a, st1, hmem0 _ ha])
        (by simp [stL, st1b, st1a]) (by simp [stL, st1b]) (by simp [stL])
    have hr7L : stL.regs 7 = BitVec.ofNat w FP := by simp [stL, st1b, st1a, st1, hr7]
    have h3' : RawCodeAt prog (base + 12) (emitStoreVar 6 1 dst) := by simpa [emitLoadVar, fLog2Loop] using h3
    have dS := detExec_storeVar (st := stE) h3' (by decide) (by decide) hMB hdst hhE (by omega) (hr7E.trans hr7L)
    have hlogLe : Nat.log 2 (mem₀ (FP + a)) ≤ Nat.log 2 (mem₀ (FP + a) + 1) := Nat.log_mono_right (Nat.le_succ _)
    refine ⟨3 + 3 + kL + 3, _, by omega, detExec_trans (detExec_trans (detExec_trans d0 d1) dL) dS,
      hhE, by dsimp [fLog2], by simp [hr7E, hr7L], fun i hi => ?_⟩
    by_cases heq : i = FP + dst
    · subst heq; dsimp only; rw [Function.update_self, Function.update_self, hr1E, Nat.zero_add]
    · dsimp only; rw [Function.update_of_ne heq, Function.update_of_ne heq, hmemE]; exact hmem0 i hi

/-- `fClog2 dst a`: exact `Nat.clog 2` in `O(log(a+1)+1)` steps when `2 * (a + 1) < 2^w`. -/
private def fClog2Loop (L : ℕ) : List RAMInstr :=
  [ .branchLt 2 0 (L + 2),
    .branchLt 4 3 (L + 5),
    .add 2 2 2,
    .add 1 1 3,
    .branchLt 4 3 L ]

private def fClog2 (dst a : ℕ) : Frag where
  len := 15
  emit := fun base =>
    emitLoadVar 6 0 a ++ [.loadImm 1 0, .loadImm 2 1, .loadImm 3 1, .loadImm 4 0] ++
    fClog2Loop (base + 7) ++ emitStoreVar 6 1 dst
  len_eq := fun _ => rfl

private lemma detExec_fClog2Loop {w memBound L a : ℕ} {prog : RAMProgram}
    (hw : 1 ≤ w) (ha2 : 2 * (a + 1) < 2 ^ w) (hcode : RawCodeAt prog L (fClog2Loop L)) :
    ∀ (d : ℕ) (k : ℕ) (st : RAMState w),
      k + d = Nat.clog 2 a →
      st.halted = false → st.pc = L →
      st.regs 0 = BitVec.ofNat w a →
      st.regs 1 = BitVec.ofNat w k →
      st.regs 2 = BitVec.ofNat w (2 ^ k) →
      st.regs 3 = BitVec.ofNat w 1 →
      st.regs 4 = BitVec.ofNat w 0 →
      ∃ (steps : ℕ) (st₁ : RAMState w),
        steps ≤ 4 * d + 2 ∧
        DetExec prog memBound steps st st₁ ∧
        st₁.halted = false ∧ st₁.pc = L + 5 ∧
        st₁.regs 1 = BitVec.ofNat w (Nat.clog 2 a) ∧
        st₁.regs 7 = st.regs 7 ∧ st₁.mem = st.mem := by
  have h1w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have h01 : (BitVec.ofNat w 0).toNat < (BitVec.ofNat w 1).toNat := by
    rw [bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt h1w]; omega
  have ha_lt : a < 2 ^ w := by omega
  have hpow_lt : 2 ^ Nat.clog 2 a < 2 ^ w := by
    by_cases ha1 : a ≤ 1
    · have : Nat.clog 2 a = 0 := by interval_cases a <;> simp
      rw [this]; simpa using h1w
    · have h1 : 1 ≤ Nat.clog 2 a := by
        have hle := Nat.le_pow_clog (by omega : 1 < 2) a
        by_contra h0
        have hc0 : Nat.clog 2 a = 0 := by omega
        rw [hc0] at hle; omega
      have hpred : 2 ^ (Nat.clog 2 a - 1) < a := by
        have hlt : Nat.clog 2 a - 1 < Nat.clog 2 a := by omega
        exact Nat.lt_of_not_ge (fun hge => Nat.not_le.mpr hlt ((Nat.clog_le_iff_le_pow (by omega)).mpr hge))
      have h2 : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
      omega
  intro d
  induction d with
  | zero =>
    intro k st hkd hh hpc hr0 hr1 hr2 hr3 hr4
    have hk : k = Nat.clog 2 a := by omega
    subst hk
    have hge : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by omega : 1 < 2) a
    have hc : ∀ i (hi : i < 5), prog[L + i]? = some ((fClog2Loop L)[i]'(by simpa [fClog2Loop] using hi)) :=
      fun i hi => hcode i (by simpa [fClog2Loop] using hi)
    have hnt : ¬((st.regs 2).toNat < (st.regs 0).toNat) := by
      rw [hr2, hr0, bv_toNat_ofNat_lt hpow_lt, bv_toNat_ofNat_lt ha_lt]; omega
    let st1 : RAMState w := { st with pc := L + 1 }
    have d0' : DetExec prog memBound 1 st st1 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fClog2Loop] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st1]; rw [if_neg hnt, hpc]) rfl rfl rfl rfl)
    let stE : RAMState w := { st with pc := L + 5 }
    have d1' : DetExec prog memBound 1 st1 stE :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fClog2Loop] using hc 1 (by omega)))
        (ramState_ext (by dsimp [st1, stE]; rw [if_pos (by rw [hr4, hr3]; exact h01)]) rfl rfl rfl rfl)
    exact ⟨2, stE, by omega, detExec_trans d0' d1', hh, rfl, hr1, rfl, rfl⟩
  | succ d ih =>
    intro k st hkd hh hpc hr0 hr1 hr2 hr3 hr4
    have hc : ∀ i (hi : i < 5), prog[L + i]? = some ((fClog2Loop L)[i]'(by simpa [fClog2Loop] using hi)) :=
      fun i hi => hcode i (by simpa [fClog2Loop] using hi)
    have hk_lt : k < Nat.clog 2 a := by omega
    have h2k_lt_a : 2 ^ k < a :=
      Nat.lt_of_not_ge (fun hge => Nat.not_le.mpr hk_lt ((Nat.clog_le_iff_le_pow (by omega)).mpr hge))
    have h2k_lt_w : 2 ^ k < 2 ^ w := Nat.lt_trans h2k_lt_a ha_lt
    have htk0 : (st.regs 2).toNat < (st.regs 0).toNat := by
      rw [hr2, hr0, bv_toNat_ofNat_lt h2k_lt_w, bv_toNat_ofNat_lt ha_lt]; exact h2k_lt_a
    let st2 : RAMState w := { st with pc := L + 2 }
    have d0' : DetExec prog memBound 1 st st2 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fClog2Loop] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st2]; rw [if_pos htk0]) rfl rfl rfl rfl)
    let r2 := Function.update st.regs 2 (BitVec.ofNat w (2 ^ (k + 1)))
    let st3 : RAMState w := { st with pc := L + 3, regs := r2 }
    have hpowS : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right (detExec_add (memBound := memBound) (st := st2) (d := 2) (a := 2) (b := 2)
        hh (by simpa [st2, fClog2Loop] using hc 2 (by omega)))
        (ramState_ext rfl (by dsimp [st2, st3, r2]; rw [hr2, bv_add_ofNat, hpowS]) rfl rfl rfl)
    let r3 := Function.update r2 1 (BitVec.ofNat w (k + 1))
    let st4 : RAMState w := { st with pc := L + 4, regs := r3 }
    have d3' : DetExec prog memBound 1 st3 st4 :=
      detExec_eq_right (detExec_add (memBound := memBound) (st := st3) (d := 1) (a := 1) (b := 3)
        hh (by simpa [st3, fClog2Loop] using hc 3 (by omega)))
        (ramState_ext rfl (by dsimp [st3, st4, r3, r2]; simp [hr1, hr3, bv_add_ofNat]) rfl rfl rfl)
    let stNext : RAMState w := { st with pc := L, regs := r3 }
    have htk4 : (st4.regs 4).toNat < (st4.regs 3).toNat := by
      have h4 : st4.regs 4 = BitVec.ofNat w 0 := by simp [st4, r3, r2, hr4]
      have h3 : st4.regs 3 = BitVec.ofNat w 1 := by simp [st4, r3, r2, hr3]
      rw [h4, h3]; exact h01
    have d4' : DetExec prog memBound 1 st4 stNext :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st4) hh (by simpa [st4, fClog2Loop] using hc 4 (by omega)))
        (ramState_ext (by dsimp [st4, stNext]; rw [if_pos htk4]) rfl rfl rfl rfl)
    obtain ⟨kRec, stEnd, hkRec, dRec, hhE, hpcE, hr1E, hr7E, hmemE⟩ :=
      ih (k + 1) stNext (by omega) hh rfl
        (by simp [stNext, r3, r2, hr0]) (by simp [stNext, r3])
        (by simp [stNext, r3, r2]) (by simp [stNext, r3, r2, hr3]) (by simp [stNext, r3, r2, hr4])
    exact ⟨_, stEnd, by omega, detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d2') d3') d4') dRec,
      hhE, hpcE, hr1E, hr7E.trans (by simp [stNext, r3, r2]), hmemE⟩

private lemma spec_fClog2 {dst a w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (ha : FP + a < memBound)
    (ha2 : 2 * (mem₀ (FP + a) + 1) < 2 ^ w)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fClog2 dst a) w FP memBound mem₀ (25 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
      (fun _ => Function.update mem₀ (FP + dst) (Nat.clog 2 (mem₀ (FP + a)))) := by
  have hclog_lt : Nat.clog 2 (mem₀ (FP + a)) < 2 ^ w := by
    have h1 := nat_clog_two_le_log_succ (mem₀ (FP + a))
    have h2 := Nat.log_le_self 2 (mem₀ (FP + a) + 1)
    omega
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases heq : i = FP + dst
    · subst heq; simp [hclog_lt]
    · rw [Function.update_of_ne heq]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fClog2 dst a)).mp hcode
    dsimp only [fClog2] at hraw
    have h012 := rawCodeAt_append_left hraw
    have h3 := rawCodeAt_append_right hraw
    have h01 := rawCodeAt_append_left h012
    have h2 := rawCodeAt_append_right h012
    have h0 := rawCodeAt_append_left h01
    have h1 := rawCodeAt_append_right h01
    have d0 := detExec_loadVar h0 (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have h10 := h1 0 (by simp); have h11 := h1 1 (by simp); have h12 := h1 2 (by simp); have h13 := h1 3 (by simp)
    simp only [emitLoadVar, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h10 h11 h12 h13
    let st1a : RAMState w := { st1 with pc := base + 4, regs := Function.update st1.regs 1 (BitVec.ofNat w 0) }
    let st1b : RAMState w := { st1a with pc := base + 5, regs := Function.update st1a.regs 2 (BitVec.ofNat w 1) }
    let st1c : RAMState w := { st1b with pc := base + 6, regs := Function.update st1b.regs 3 (BitVec.ofNat w 1) }
    let stL : RAMState w := { st1c with pc := base + 7, regs := Function.update st1c.regs 4 (BitVec.ofNat w 0) }
    have d1 : DetExec prog memBound 4 st1 stL :=
      detExec_trans (detExec_trans (detExec_trans
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1) (d := 1) (val := 0) hh (by simpa [st1] using h10)) (ramState_ext rfl rfl rfl rfl rfl))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1a) (d := 2) (val := 1) hh (by simpa [st1a] using h11)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1b) (d := 3) (val := 1) hh (by simpa [st1b] using h12)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1c) (d := 4) (val := 0) hh (by simpa [st1c] using h13)) (ramState_ext rfl rfl rfl rfl rfl))
    have h2' : RawCodeAt prog (base + 7) (fClog2Loop (base + 7)) := by simpa [emitLoadVar] using h2
    obtain ⟨kL, stE, hkL, dL, hhE, hpcE, hr1E, hr7E, hmemE⟩ :=
      detExec_fClog2Loop hw ha2 h2' (Nat.clog 2 (mem₀ (FP + a))) 0 stL (Nat.zero_add _) hh rfl
        (by simp [stL, st1c, st1b, st1a, st1, hmem0 _ ha])
        (by simp [stL, st1c, st1b, st1a]) (by simp [stL, st1c, st1b]) (by simp [stL, st1c]) (by simp [stL])
    have hr7L : stL.regs 7 = BitVec.ofNat w FP := by simp [stL, st1c, st1b, st1a, st1, hr7]
    have h3' : RawCodeAt prog (base + 12) (emitStoreVar 6 1 dst) := by simpa [emitLoadVar, fClog2Loop] using h3
    have dS := detExec_storeVar (st := stE) h3' (by decide) (by decide) hMB hdst hhE (by omega) (hr7E.trans hr7L)
    have hcl := nat_clog_two_le_log_succ (mem₀ (FP + a))
    refine ⟨3 + 4 + kL + 3, _, by omega, detExec_trans (detExec_trans (detExec_trans d0 d1) dL) dS,
      hhE, by dsimp [fClog2], by simp [hr7E, hr7L], fun i hi => ?_⟩
    by_cases heq : i = FP + dst
    · subst heq; dsimp only; rw [Function.update_self, Function.update_self, hr1E]
    · dsimp only; rw [Function.update_of_ne heq, Function.update_of_ne heq, hmemE]; exact hmem0 i hi

/-- `fDivMod dstQ dstR a b`: binary long division in `O(log(a+1)+1)` steps. -/
private def fDivLoop1 (L1 : ℕ) : List RAMInstr :=
  [ .branchLt 3 5 (L1 + 2),
    .branchLt 6 4 (L1 + 5),
    .add 3 3 3,
    .add 4 4 4,
    .branchLt 6 4 L1 ]

private def fDivLoop2 (L2 : ℕ) : List RAMInstr :=
  [ .branchLt 5 4 (L2 + 2),
    .branchLt 6 5 (L2 + 8),
    .shr 3 3 5,
    .shr 4 4 5,
    .branchLt 0 3 (L2 + 7),
    .sub 0 0 3,
    .add 2 2 4,
    .branchLt 6 5 L2 ]

private def fDivMod (dstQ dstR a b : ℕ) : Frag where
  len := 31
  emit := fun base =>
    emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
    [.loadImm 2 0, .loadImm 4 1, .loadImm 6 0, .add 3 1 6, .add 5 0 4] ++
    fDivLoop1 (base + 11) ++ [.loadImm 5 1] ++ fDivLoop2 (base + 17) ++
    emitStoreVar 6 2 dstQ ++ emitStoreVar 6 0 dstR
  len_eq := fun _ => rfl

private lemma detExec_fDivLoop1 {w memBound L1 a b : ℕ} {prog : RAMProgram}
    (hb : 1 ≤ b) (hb_lt : b < 2 ^ w) (ha2 : 2 * (a + 1) < 2 ^ w)
    (hcode : RawCodeAt prog L1 (fDivLoop1 L1)) :
    ∀ (d : ℕ) (k : ℕ) (st : RAMState w),
      (∀ j, j < d → b * 2 ^ (k + j) ≤ a) →
      a < b * 2 ^ (k + d) →
      b * 2 ^ k < 2 ^ w →
      st.halted = false → st.pc = L1 →
      st.regs 0 = BitVec.ofNat w a →
      st.regs 1 = BitVec.ofNat w b →
      st.regs 2 = BitVec.ofNat w 0 →
      st.regs 3 = BitVec.ofNat w (b * 2 ^ k) →
      st.regs 4 = BitVec.ofNat w (2 ^ k) →
      st.regs 5 = BitVec.ofNat w (a + 1) →
      st.regs 6 = BitVec.ofNat w 0 →
      ∃ (steps : ℕ) (st₁ : RAMState w),
        steps ≤ 4 * d + 2 ∧
        DetExec prog memBound steps st st₁ ∧
        st₁.halted = false ∧ st₁.pc = L1 + 5 ∧
        b * 2 ^ (k + d) < 2 ^ w ∧
        st₁.regs 0 = BitVec.ofNat w a ∧
        st₁.regs 1 = BitVec.ofNat w b ∧
        st₁.regs 2 = BitVec.ofNat w 0 ∧
        st₁.regs 3 = BitVec.ofNat w (b * 2 ^ (k + d)) ∧
        st₁.regs 4 = BitVec.ofNat w (2 ^ (k + d)) ∧
        st₁.regs 6 = BitVec.ofNat w 0 ∧
        st₁.regs 7 = st.regs 7 ∧ st₁.mem = st.mem := by
  have h0_lt : 0 < 2 ^ w := Nat.two_pow_pos w
  intro d
  induction d with
  | zero =>
    intro k st _ hgt hltw hh hpc hr0 hr1 hr2 hr3 hr4 hr5 hr6
    have hc : ∀ i (hi : i < 5), prog[L1 + i]? = some ((fDivLoop1 L1)[i]'(by simpa [fDivLoop1] using hi)) :=
      fun i hi => hcode i (by simpa [fDivLoop1] using hi)
    have hpow_lt : 2 ^ k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hb) hltw
    have hnt : ¬((st.regs 3).toNat < (st.regs 5).toNat) := by
      simp only [Nat.add_zero] at hgt
      rw [hr3, hr5, bv_toNat_ofNat_lt hltw, bv_toNat_ofNat_lt (by omega)]; omega
    let st1 : RAMState w := { st with pc := L1 + 1 }
    have d0' : DetExec prog memBound 1 st st1 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fDivLoop1] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st1]; rw [if_neg hnt, hpc]) rfl rfl rfl rfl)
    let stE : RAMState w := { st with pc := L1 + 5 }
    have htk1 : (st1.regs 6).toNat < (st1.regs 4).toNat := by
      dsimp only [st1]; rw [hr6, hr4, bv_toNat_ofNat_lt h0_lt, bv_toNat_ofNat_lt hpow_lt]; exact Nat.two_pow_pos k
    have d1' : DetExec prog memBound 1 st1 stE :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fDivLoop1] using hc 1 (by omega)))
        (ramState_ext (by dsimp [st1, stE]; rw [if_pos htk1]) rfl rfl rfl rfl)
    exact ⟨2, stE, by omega, detExec_trans d0' d1', hh, rfl, by simpa using hltw,
      hr0, hr1, hr2, by simpa using hr3, by simpa using hr4, hr6, rfl, rfl⟩
  | succ d ih =>
    intro k st hle hgt hltw hh hpc hr0 hr1 hr2 hr3 hr4 hr5 hr6
    have hc : ∀ i (hi : i < 5), prog[L1 + i]? = some ((fDivLoop1 L1)[i]'(by simpa [fDivLoop1] using hi)) :=
      fun i hi => hcode i (by simpa [fDivLoop1] using hi)
    have hle0 : b * 2 ^ k ≤ a := by simpa using hle 0 (Nat.zero_lt_succ d)
    have htk0 : (st.regs 3).toNat < (st.regs 5).toNat := by
      rw [hr3, hr5, bv_toNat_ofNat_lt hltw, bv_toNat_ofNat_lt (by omega)]; omega
    let st2 : RAMState w := { st with pc := L1 + 2 }
    have d0' : DetExec prog memBound 1 st st2 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fDivLoop1] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st2]; rw [if_pos htk0]) rfl rfl rfl rfl)
    have hnext_w : b * 2 ^ (k + 1) < 2 ^ w := by rw [pow_succ, ← Nat.mul_assoc]; omega
    have hpow_next_w : 2 ^ (k + 1) < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hb) hnext_w
    let r2 := Function.update st.regs 3 (BitVec.ofNat w (b * 2 ^ (k + 1)))
    let st3 : RAMState w := { st with pc := L1 + 3, regs := r2 }
    have hmul2 : b * 2 ^ k + b * 2 ^ k = b * 2 ^ (k + 1) := by rw [pow_succ]; ring
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right (detExec_add (memBound := memBound) (st := st2) (d := 3) (a := 3) (b := 3)
        hh (by simpa [st2, fDivLoop1] using hc 2 (by omega)))
        (ramState_ext rfl (by dsimp [st2, st3, r2]; rw [hr3, bv_add_ofNat, hmul2]) rfl rfl rfl)
    let r3 := Function.update r2 4 (BitVec.ofNat w (2 ^ (k + 1)))
    let st4 : RAMState w := { st with pc := L1 + 4, regs := r3 }
    have hpow2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have d3' : DetExec prog memBound 1 st3 st4 :=
      detExec_eq_right (detExec_add (memBound := memBound) (st := st3) (d := 4) (a := 4) (b := 4)
        hh (by simpa [st3, fDivLoop1] using hc 3 (by omega)))
        (ramState_ext rfl (by dsimp [st3, st4, r3, r2]; simp [hr4, bv_add_ofNat, hpow2]) rfl rfl rfl)
    let stNext : RAMState w := { st with pc := L1, regs := r3 }
    have htk4 : (st4.regs 6).toNat < (st4.regs 4).toNat := by
      have h6 : st4.regs 6 = BitVec.ofNat w 0 := by simp [st4, r3, r2, hr6]
      have h4 : st4.regs 4 = BitVec.ofNat w (2 ^ (k + 1)) := by simp [st4, r3]
      rw [h6, h4, bv_toNat_ofNat_lt h0_lt, bv_toNat_ofNat_lt hpow_next_w]; exact Nat.two_pow_pos _
    have d4' : DetExec prog memBound 1 st4 stNext :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st4) hh (by simpa [st4, fDivLoop1] using hc 4 (by omega)))
        (ramState_ext (by dsimp [st4, stNext]; rw [if_pos htk4]) rfl rfl rfl rfl)
    obtain ⟨kRec, stEnd, hkRec, dRec, hhE, hpcE, hbwE, hE0, hE1, hE2, hE3, hE4, hE6, hE7, hEmem⟩ :=
      ih (k + 1) stNext
        (fun j hj => by
          have := hle (j + 1) (by omega)
          have heq : k + 1 + j = k + (j + 1) := by omega
          rwa [heq])
        (by
          have heq : k + 1 + d = k + (d + 1) := by omega
          rwa [heq]) hnext_w hh rfl
        (by simp [stNext, r3, r2, hr0]) (by simp [stNext, r3, r2, hr1])
        (by simp [stNext, r3, r2, hr2]) (by simp [stNext, r3, r2])
        (by simp [stNext, r3]) (by simp [stNext, r3, r2, hr5]) (by simp [stNext, r3, r2, hr6])
    have hkd : k + 1 + d = k + (d + 1) := by omega
    rw [hkd] at hbwE hE3 hE4
    exact ⟨_, stEnd, by omega, detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d2') d3') d4') dRec,
      hhE, hpcE, hbwE, hE0, hE1, hE2, hE3, hE4, hE6, hE7.trans (by simp [stNext, r3, r2]), hEmem⟩

private lemma detExec_fDivLoop2 {w memBound L2 a b : ℕ} {prog : RAMProgram}
    (hw : 1 ≤ w) (hb : 1 ≤ b) (_ha_lt : a < 2 ^ w)
    (hcode : RawCodeAt prog L2 (fDivLoop2 L2)) :
    ∀ (j : ℕ) (q rem : ℕ) (st : RAMState w),
      q * b + rem = a →
      rem < b * 2 ^ j →
      b * 2 ^ j < 2 ^ w →
      st.halted = false → st.pc = L2 →
      st.regs 0 = BitVec.ofNat w rem →
      st.regs 2 = BitVec.ofNat w q →
      st.regs 3 = BitVec.ofNat w (b * 2 ^ j) →
      st.regs 4 = BitVec.ofNat w (2 ^ j) →
      st.regs 5 = BitVec.ofNat w 1 →
      st.regs 6 = BitVec.ofNat w 0 →
      ∃ (steps : ℕ) (st₁ : RAMState w),
        steps ≤ 8 * j + 2 ∧
        DetExec prog memBound steps st st₁ ∧
        st₁.halted = false ∧ st₁.pc = L2 + 8 ∧
        st₁.regs 2 = BitVec.ofNat w (a / b) ∧
        st₁.regs 0 = BitVec.ofNat w (a % b) ∧
        st₁.regs 7 = st.regs 7 ∧ st₁.mem = st.mem := by
  have h1w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have h01 : (BitVec.ofNat w 0).toNat < (BitVec.ofNat w 1).toNat := by
    rw [bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt h1w]; omega
  intro j
  induction j with
  | zero =>
    intro q rem st hinv hrem hltw hh hpc hr0 hr2 hr3 hr4 hr5 hr6
    have hc : ∀ i (hi : i < 8), prog[L2 + i]? = some ((fDivLoop2 L2)[i]'(by simpa [fDivLoop2] using hi)) :=
      fun i hi => hcode i (by simpa [fDivLoop2] using hi)
    have hnt : ¬((st.regs 5).toNat < (st.regs 4).toNat) := by
      rw [hr5, hr4]; simp
    let st1 : RAMState w := { st with pc := L2 + 1 }
    have d0' : DetExec prog memBound 1 st st1 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fDivLoop2] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st1]; rw [if_neg hnt, hpc]) rfl rfl rfl rfl)
    let stE : RAMState w := { st with pc := L2 + 8 }
    have d1' : DetExec prog memBound 1 st1 stE :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fDivLoop2] using hc 1 (by omega)))
        (ramState_ext (by dsimp [st1, stE]; rw [if_pos (by rw [hr6, hr5]; exact h01)]) rfl rfl rfl rfl)
    have hrem_b : rem < b := by simpa using hrem
    have hq_eq : q = a / b := by
      have := Nat.div_eq_of_eq_mul_left (by omega : 0 < b) (by omega : a - rem = q * b)
      have h1 : a / b = (rem + b * q) / b := by rw [← hinv]; ring_nf
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hrem_b, Nat.zero_add]
    have hr_eq : rem = a % b := by
      have h1 : a % b = (rem + b * q) % b := by rw [← hinv]; ring_nf
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_b]
    exact ⟨2, stE, by omega, detExec_trans d0' d1', hh, rfl,
      by simpa [stE, hq_eq] using hr2, by simpa [stE, hr_eq] using hr0, rfl, rfl⟩
  | succ j ih =>
    intro q rem st hinv hrem hltw hh hpc hr0 hr2 hr3 hr4 hr5 hr6
    have hc : ∀ i (hi : i < 8), prog[L2 + i]? = some ((fDivLoop2 L2)[i]'(by simpa [fDivLoop2] using hi)) :=
      fun i hi => hcode i (by simpa [fDivLoop2] using hi)
    have hpow_lt : 2 ^ (j + 1) < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hb) hltw
    have htk0 : (st.regs 5).toNat < (st.regs 4).toNat := by
      rw [hr5, hr4, bv_toNat_ofNat_lt h1w, bv_toNat_ofNat_lt hpow_lt]
      have := Nat.two_pow_pos j; rw [pow_succ]; omega
    let st2 : RAMState w := { st with pc := L2 + 2 }
    have d0' : DetExec prog memBound 1 st st2 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fDivLoop2] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st2]; rw [if_pos htk0]) rfl rfl rfl rfl)
    have hhalf_b : (b * 2 ^ (j + 1)) / 2 = b * 2 ^ j := by rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by omega)
    have hhalf_p : (2 ^ (j + 1)) / 2 = 2 ^ j := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
    have hlt_half : b * 2 ^ j < 2 ^ w := by rw [pow_succ, ← Nat.mul_assoc] at hltw; omega
    let r2 := Function.update st.regs 3 (BitVec.ofNat w (b * 2 ^ j))
    let st3 : RAMState w := { st with pc := L2 + 3, regs := r2 }
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right (detExec_shr (memBound := memBound) (st := st2) (d := 3) (a := 3) (b := 5)
        hh (by simpa [st2, fDivLoop2] using hc 2 (by omega)))
        (ramState_ext rfl (by dsimp [st2, st3, r2]; rw [hr3, hr5, bv_toNat_ofNat_lt h1w, bv_shr_ofNat hltw, Nat.shiftRight_eq_div_pow, pow_one, hhalf_b]) rfl rfl rfl)
    let r3 := Function.update r2 4 (BitVec.ofNat w (2 ^ j))
    let st4 : RAMState w := { st with pc := L2 + 4, regs := r3 }
    have d3' : DetExec prog memBound 1 st3 st4 :=
      detExec_eq_right (detExec_shr (memBound := memBound) (st := st3) (d := 4) (a := 4) (b := 5)
        hh (by simpa [st3, fDivLoop2] using hc 3 (by omega)))
        (ramState_ext rfl (by dsimp [st3, st4, r3, r2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr4, hr5, bv_toNat_ofNat_lt h1w, bv_shr_ofNat hpow_lt, Nat.shiftRight_eq_div_pow, pow_one, hhalf_p]) rfl rfl rfl)
    have hrem_w : rem < 2 ^ w := Nat.lt_trans hrem hltw
    have d4 := detExec_branchLt (memBound := memBound) (st := st4) hh (by simpa [st4, fDivLoop2] using hc 4 (by omega))
    let rem' := if rem < b * 2 ^ j then rem else rem - b * 2 ^ j
    let q' := if rem < b * 2 ^ j then q else q + 2 ^ j
    have hstep47 : ∃ (k47 : ℕ) (r7 : Fin 8 → BitVec w),
        k47 ≤ 3 ∧ DetExec prog memBound k47 st4 { st with pc := L2 + 7, regs := r7 } ∧
        r7 0 = BitVec.ofNat w rem' ∧ r7 2 = BitVec.ofNat w q' ∧
        r7 3 = BitVec.ofNat w (b * 2 ^ j) ∧ r7 4 = BitVec.ofNat w (2 ^ j) ∧
        r7 5 = BitVec.ofNat w 1 ∧ r7 6 = BitVec.ofNat w 0 ∧ r7 7 = st.regs 7 := by
      by_cases hlt : rem < b * 2 ^ j
      · have htk4 : (st4.regs 0).toNat < (st4.regs 3).toNat := by
          have h0 : st4.regs 0 = BitVec.ofNat w rem := by simp [st4, r3, r2, hr0]
          have h3 : st4.regs 3 = BitVec.ofNat w (b * 2 ^ j) := by simp [st4, r3, r2]
          rw [h0, h3, bv_toNat_ofNat_lt hrem_w, bv_toNat_ofNat_lt hlt_half]; exact hlt
        refine ⟨1, r3, by omega, detExec_eq_right d4 (ramState_ext (by dsimp [st4]; rw [if_pos htk4]) rfl rfl rfl rfl),
          by simp [r3, r2, hr0, rem', hlt], by simp [r3, r2, hr2, q', hlt],
          by simp [r3, r2], by simp [r3], by simp [r3, r2, hr5], by simp [r3, r2, hr6], by simp [r3, r2]⟩
      · have hnt4 : ¬((st4.regs 0).toNat < (st4.regs 3).toNat) := by
          have h0 : st4.regs 0 = BitVec.ofNat w rem := by simp [st4, r3, r2, hr0]
          have h3 : st4.regs 3 = BitVec.ofNat w (b * 2 ^ j) := by simp [st4, r3, r2]
          rw [h0, h3, bv_toNat_ofNat_lt hrem_w, bv_toNat_ofNat_lt hlt_half]; exact hlt
        let st5 : RAMState w := { st with pc := L2 + 5, regs := r3 }
        have d4' : DetExec prog memBound 1 st4 st5 :=
          detExec_eq_right d4 (ramState_ext (by dsimp [st4, st5]; rw [if_neg hnt4]) rfl rfl rfl rfl)
        let r5 := Function.update r3 0 (BitVec.ofNat w (rem - b * 2 ^ j))
        let st6 : RAMState w := { st with pc := L2 + 6, regs := r5 }
        have hsub0 : r3 0 - r3 3 = BitVec.ofNat w (rem - b * 2 ^ j) := by
          have h0 : r3 0 = BitVec.ofNat w rem := by simp [r3, r2, hr0]
          have h3 : r3 3 = BitVec.ofNat w (b * 2 ^ j) := by simp [r3, r2]
          rw [h0, h3, bv_sub_ofNat_of_le hrem_w (Nat.le_of_not_lt hlt)]
        have d5' : DetExec prog memBound 1 st5 st6 :=
          detExec_eq_right (detExec_sub (memBound := memBound) (st := st5) (d := 0) (a := 0) (b := 3)
            hh (by simpa [st5, fDivLoop2] using hc 5 (by omega)))
            (ramState_ext rfl (by dsimp [st5, st6, r5]; rw [hsub0]) rfl rfl rfl)
        let r6 := Function.update r5 2 (BitVec.ofNat w (q + 2 ^ j))
        have hadd2 : r5 2 + r5 4 = BitVec.ofNat w (q + 2 ^ j) := by
          have h2 : r5 2 = BitVec.ofNat w q := by simp [r5, r3, r2, hr2]
          have h4 : r5 4 = BitVec.ofNat w (2 ^ j) := by simp [r5, r3]
          rw [h2, h4, bv_add_ofNat]
        have d6' : DetExec prog memBound 1 st6 { st with pc := L2 + 7, regs := r6 } :=
          detExec_eq_right (detExec_add (memBound := memBound) (st := st6) (d := 2) (a := 2) (b := 4)
            hh (by simpa [st6, fDivLoop2] using hc 6 (by omega)))
            (ramState_ext rfl (by dsimp [st6, r6]; rw [hadd2]) rfl rfl rfl)
        refine ⟨3, r6, le_rfl, detExec_trans (detExec_trans d4' d5') d6',
          by simp [r6, r5, rem', hlt], by simp [r6, q', hlt],
          by simp [r6, r5, r3, r2], by simp [r6, r5, r3],
          by simp [r6, r5, r3, r2, hr5], by simp [r6, r5, r3, r2, hr6], by simp [r6, r5, r3, r2]⟩
    rcases hstep47 with ⟨k47, r7, hk47, d47, h70, h72, h73, h74, h75, h76, h77⟩
    let st7 : RAMState w := { st with pc := L2 + 7, regs := r7 }
    let stNext : RAMState w := { st with pc := L2, regs := r7 }
    have d7' : DetExec prog memBound 1 st7 stNext :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st7) hh (by simpa [st7, fDivLoop2] using hc 7 (by omega)))
        (ramState_ext (by dsimp [st7, stNext]; rw [if_pos (by rw [h76, h75]; exact h01)]) rfl rfl rfl rfl)
    have hinv' : q' * b + rem' = a := by
      dsimp only [q', rem']
      split_ifs with hlt
      · exact hinv
      · have hge : b * 2 ^ j ≤ rem := Nat.le_of_not_lt hlt
        calc (q + 2 ^ j) * b + (rem - b * 2 ^ j)
            = q * b + (b * 2 ^ j + (rem - b * 2 ^ j)) := by ring
          _ = q * b + rem := by rw [Nat.add_sub_of_le hge]
          _ = a := hinv
    have hrem' : rem' < b * 2 ^ j := by
      dsimp only [rem']
      split_ifs with hlt
      · exact hlt
      · rw [pow_succ, ← Nat.mul_assoc] at hrem; omega
    obtain ⟨kRec, stEnd, hkRec, dRec, hhE, hpcE, hqE, hrE, hr7E, hmemE⟩ :=
      ih q' rem' stNext hinv' hrem' hlt_half hh rfl h70 h72 h73 h74 h75 h76
    exact ⟨_, stEnd, by omega, detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d2') d3') d47) d7') dRec,
      hhE, hpcE, hqE, hrE, hr7E.trans h77, hmemE⟩

private lemma spec_fDivMod {dstQ dstR a b w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (_hdst : dstQ ≠ dstR)
    (hdQ : FP + dstQ < memBound) (hdR : FP + dstR < memBound)
    (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hb1 : 1 ≤ mem₀ (FP + b)) (ha2 : 2 * (mem₀ (FP + a) + 1) < 2 ^ w)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fDivMod dstQ dstR a b) w FP memBound mem₀
      (40 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
      (fun _ => Function.update
        (Function.update mem₀ (FP + dstQ) (mem₀ (FP + a) / mem₀ (FP + b)))
        (FP + dstR) (mem₀ (FP + a) % mem₀ (FP + b))) := by
  have hq_lt : mem₀ (FP + a) / mem₀ (FP + b) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hMem₀ _ ha)
  have hr_lt : mem₀ (FP + a) % mem₀ (FP + b) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hMem₀ _ ha)
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨fun hi => ?_, fun hi => ?_⟩) ?_
  · by_cases hR : i = FP + dstR
    · subst hR; simp [hr_lt]
    · rw [Function.update_of_ne hR]
      by_cases hQ : i = FP + dstQ
      · subst hQ; simp [hq_lt]
      · rw [Function.update_of_ne hQ]; exact hMem₀ i hi
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ hh hpc hr7 hmem0
    have hraw := (codeAt_iff_raw prog base (fDivMod dstQ dstR a b)).mp hcode
    dsimp only [fDivMod] at hraw
    have hP0 := rawCodeAt_append_left hraw
    have hSR := rawCodeAt_append_right hraw
    have hP1 := rawCodeAt_append_left hP0
    have hSQ := rawCodeAt_append_right hP0
    have hP2 := rawCodeAt_append_left hP1
    have hL2 := rawCodeAt_append_right hP1
    have hP3 := rawCodeAt_append_left hP2
    have hM5 := rawCodeAt_append_right hP2
    have hP4 := rawCodeAt_append_left hP3
    have hL1 := rawCodeAt_append_right hP3
    have hP5 := rawCodeAt_append_left hP4
    have hSet := rawCodeAt_append_right hP4
    have d0 := detExec_loadVar (rawCodeAt_append_left hP5) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hP5)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with pc := base + 6
                 regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have hs0 := hSet 0 (by simp); have hs1 := hSet 1 (by simp); have hs2 := hSet 2 (by simp)
    have hs3 := hSet 3 (by simp); have hs4 := hSet 4 (by simp)
    simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hs0 hs1 hs2 hs3 hs4
    let st2a : RAMState w := { st2 with pc := base + 7, regs := Function.update st2.regs 2 (BitVec.ofNat w 0) }
    let st2b : RAMState w := { st2a with pc := base + 8, regs := Function.update st2a.regs 4 (BitVec.ofNat w 1) }
    let st2c : RAMState w := { st2b with pc := base + 9, regs := Function.update st2b.regs 6 (BitVec.ofNat w 0) }
    let st2d : RAMState w := { st2c with pc := base + 10, regs := Function.update st2c.regs 3 (BitVec.ofNat w (mem₀ (FP + b))) }
    let stL1 : RAMState w := { st2d with pc := base + 11, regs := Function.update st2d.regs 5 (BitVec.ofNat w (mem₀ (FP + a) + 1)) }
    have d2a' : DetExec prog memBound 1 st2 st2a :=
      detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2) (d := 2) (val := 0) hh (by simpa [st2] using hs0)) (ramState_ext rfl rfl rfl rfl rfl)
    have d2b' : DetExec prog memBound 1 st2a st2b :=
      detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2a) (d := 4) (val := 1) hh (by simpa [st2a] using hs1)) (ramState_ext rfl rfl rfl rfl rfl)
    have d2c' : DetExec prog memBound 1 st2b st2c :=
      detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st2b) (d := 6) (val := 0) hh (by simpa [st2b] using hs2)) (ramState_ext rfl rfl rfl rfl rfl)
    have hadd3 : st2c.regs 1 + st2c.regs 6 = BitVec.ofNat w (mem₀ (FP + b)) := by
      have h1 : st2c.regs 1 = BitVec.ofNat w (mem₀ (FP + b)) := by simp [st2c, st2b, st2a, st2, st1, hmem0 _ hb]
      have h6 : st2c.regs 6 = BitVec.ofNat w 0 := by simp [st2c]
      rw [h1, h6, bv_add_ofNat, Nat.add_zero]
    have d2d' : DetExec prog memBound 1 st2c st2d :=
      detExec_eq_right (detExec_add (memBound := memBound) (st := st2c) (d := 3) (a := 1) (b := 6) hh (by simpa [st2c] using hs3))
        (ramState_ext rfl (by dsimp [st2d]; rw [hadd3]) rfl rfl rfl)
    have hadd5 : st2d.regs 0 + st2d.regs 4 = BitVec.ofNat w (mem₀ (FP + a) + 1) := by
      have h0 : st2d.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) := by simp [st2d, st2c, st2b, st2a, st2, st1, hmem0 _ ha]
      have h4 : st2d.regs 4 = BitVec.ofNat w 1 := by simp [st2d, st2c, st2b]
      rw [h0, h4, bv_add_ofNat]
    have d2e' : DetExec prog memBound 1 st2d stL1 :=
      detExec_eq_right (detExec_add (memBound := memBound) (st := st2d) (d := 5) (a := 0) (b := 4) hh (by simpa [st2d] using hs4))
        (ramState_ext rfl (by dsimp [stL1]; rw [hadd5]) rfl rfl rfl)
    have dSet := detExec_trans (detExec_trans (detExec_trans (detExec_trans d2a' d2b') d2c') d2d') d2e'
    -- Choose exact doubling count `dCnt`
    let dCnt : ℕ := if mem₀ (FP + a) < mem₀ (FP + b) then 0 else Nat.log 2 (mem₀ (FP + a) / mem₀ (FP + b)) + 1
    have hdCnt_le : dCnt ≤ Nat.log 2 (mem₀ (FP + a) + 1) + 1 := by
      dsimp only [dCnt]; split_ifs
      · omega
      · have hle1 : mem₀ (FP + a) / mem₀ (FP + b) ≤ mem₀ (FP + a) + 1 :=
          Nat.le_trans (Nat.div_le_self _ _) (Nat.le_add_right _ 1)
        have := Nat.log_mono_right (b := 2) hle1
        omega
    have hd_hle : ∀ j, j < dCnt → mem₀ (FP + b) * 2 ^ (0 + j) ≤ mem₀ (FP + a) := by
      intro j hj
      dsimp only [dCnt] at hj
      split_ifs at hj with hlt
      · omega
      · rw [Nat.zero_add]
        have hj' : j ≤ Nat.log 2 (mem₀ (FP + a) / mem₀ (FP + b)) := by omega
        have hpow : 2 ^ j ≤ mem₀ (FP + a) / mem₀ (FP + b) :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) hj')
            (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_lt hlt) hb1)))
        exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) (Nat.mul_div_le _ _)
    have hd_hgt : mem₀ (FP + a) < mem₀ (FP + b) * 2 ^ (0 + dCnt) := by
      dsimp only [dCnt]; rw [Nat.zero_add]
      split_ifs with hlt
      · simpa using hlt
      · have hlt2 : mem₀ (FP + a) / mem₀ (FP + b) + 1 ≤ 2 ^ (Nat.log 2 (mem₀ (FP + a) / mem₀ (FP + b)) + 1) :=
          Nat.add_one_le_iff.mpr (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (mem₀ (FP + a) / mem₀ (FP + b)))
        have hmul := Nat.mul_le_mul_left (mem₀ (FP + b)) hlt2
        have hdiv := Nat.lt_mul_div_succ (mem₀ (FP + a)) (by omega : 0 < mem₀ (FP + b))
        exact Nat.lt_of_lt_of_le hdiv hmul
    have hL1' : RawCodeAt prog (base + 11) (fDivLoop1 (base + 11)) := by simpa [emitLoadVar] using hL1
    obtain ⟨k1, stM, hk1, dL1, hhM, hpcM, hbwM, hM0, _, hM2, hM3, hM4, hM6, hM7, hMmem⟩ :=
      detExec_fDivLoop1 hb1 (hMem₀ _ hb) ha2 hL1' dCnt 0 stL1 hd_hle hd_hgt
        (by simpa using hMem₀ _ hb) hh rfl
        (by simp [stL1, st2d, st2c, st2b, st2a, st2, st1, hmem0 _ ha])
        (by simp [stL1, st2d, st2c, st2b, st2a, st2, st1, hmem0 _ hb])
        (by simp [stL1, st2d, st2c, st2b, st2a]) (by simp [stL1, st2d])
        (by simp [stL1, st2d, st2c, st2b]) (by simp [stL1]) (by simp [stL1, st2d, st2c])
    have hM5code := hM5 0 (by simp)
    simp only [emitLoadVar, fDivLoop1, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, Nat.add_zero] at hM5code
    let stL2 : RAMState w := { stM with pc := base + 17, regs := Function.update stM.regs 5 (BitVec.ofNat w 1) }
    have dM5 : DetExec prog memBound 1 stM stL2 :=
      detExec_eq_right (detExec_loadImm (memBound := memBound) (st := stM) (d := 5) (val := 1) hhM (by simpa [hpcM] using hM5code))
        (ramState_ext (by dsimp [stL2]; omega) rfl rfl rfl rfl)
    have hL2' : RawCodeAt prog (base + 17) (fDivLoop2 (base + 17)) := by
      simpa [emitLoadVar, fDivLoop1] using hL2
    rw [Nat.zero_add] at hbwM hM3 hM4 hd_hgt
    obtain ⟨k2, stE, hk2, dL2, hhE, hpcE, hqE, hrE, hr7E, hmemE⟩ :=
      detExec_fDivLoop2 hw hb1 (hMem₀ _ ha) hL2' dCnt 0 (mem₀ (FP + a)) stL2
        (by simp) hd_hgt hbwM hhM rfl
        (by simp [stL2, hM0]) (by simp [stL2, hM2]) (by simp [stL2, hM3])
        (by simp [stL2, hM4]) (by simp [stL2]) (by simp [stL2, hM6])
    have hr7L1 : stL1.regs 7 = BitVec.ofNat w FP := by simp [stL1, st2d, st2c, st2b, st2a, st2, st1, hr7]
    have hr7E' : stE.regs 7 = BitVec.ofNat w FP := by
      rw [hr7E]; simp [stL2, hM7, hr7L1]
    have hSQ' : RawCodeAt prog (base + 25) (emitStoreVar 6 2 dstQ) := by
      simpa [emitLoadVar, fDivLoop1, fDivLoop2] using hSQ
    have hSR' : RawCodeAt prog (base + 28) (emitStoreVar 6 0 dstR) := by
      simpa [emitLoadVar, emitStoreVar, fDivLoop1, fDivLoop2] using hSR
    have dSQ := detExec_storeVar (st := stE) hSQ' (by decide) (by decide) hMB hdQ hhE (by omega) hr7E'
    let stQ : RAMState w :=
      { stE with pc := base + 28
                 regs := Function.update stE.regs 6 (BitVec.ofNat w (FP + dstQ))
                 mem := Function.update stE.mem (FP + dstQ) (stE.regs 2) }
    have dSR := detExec_storeVar (st := stQ) hSR' (by decide) (by decide) hMB hdR hhE rfl (by simp [stQ, hr7E'])
    refine ⟨3 + 3 + 5 + k1 + 1 + k2 + 3 + 3, _, by omega,
      detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans d0 d1') dSet) dL1) dM5) dL2) dSQ) dSR,
      hhE, by dsimp [fDivMod], by simp [stQ, hr7E'], fun i hi => ?_⟩
    by_cases hR : i = FP + dstR
    · subst hR; dsimp only; rw [Function.update_self, Function.update_self]
      have h0Q : stQ.regs 0 = BitVec.ofNat w (mem₀ (FP + a) % mem₀ (FP + b)) := by simp [stQ, hrE]
      exact h0Q
    · dsimp only; rw [Function.update_of_ne hR, Function.update_of_ne hR]
      by_cases hQ : i = FP + dstQ
      · subst hQ; dsimp only [stQ]; rw [Function.update_self, Function.update_self, hqE]
      · dsimp only [stQ]; rw [Function.update_of_ne hQ, Function.update_of_ne hQ, hmemE, hMmem]; exact hmem0 i hi

/-! ## Section 6: Control Flow, Nondeterminism, and `fInitRun` (Clauses 1, 2, 4, 21–24) -/

private lemma runSpec_congr_origMem {w : ℕ} {prog : RAMProgram} {memBound T m : ℕ}
    {orig₁ orig₂ : ℕ → BitVec w} {st : RAMState w} {outMem : Fin m → (ℕ → ℕ)}
    (horig : ∀ a, memBound ≤ a → orig₁ a = orig₂ a)
    (h : RunSpec prog memBound orig₁ T st m outMem) :
    RunSpec prog memBound orig₂ T st m outMem :=
  ⟨fun coins => ⟨(h.1 coins).1, fun a ha => ((h.1 coins).2 a ha).trans (horig a ha)⟩, h.2⟩

private lemma out_rem_cast {b : ℕ} {m_rem : Fin b → ℕ}
    {out_rem : ∀ i : Fin b, Fin (m_rem i) → (ℕ → ℕ)}
    {i₁ i₂ : Fin b} (h : i₁ = i₂) (k : Fin (m_rem i₁)) :
    out_rem i₂ (k.cast (congrArg m_rem h)) = out_rem i₁ k := by
  subst h; rfl

private lemma out_rem_sigma_eq {n b : ℕ} {m_rem : Fin b → ℕ}
    {out_rem : ∀ i : Fin b, Fin (m_rem i) → (ℕ → ℕ)}
    {f : Fin n → Fin b} {p q : Σ j : Fin n, Fin (m_rem (f j))}
    (h : p = q) : out_rem (f p.1) p.2 = out_rem (f q.1) q.2 := by
  subst h; rfl

/-- Clause (1): monotonicity in step budget and branch re-indexing. -/
private lemma spec_mono_reindex {f : Frag} {w FP memBound S S' m m' : ℕ}
    {mem₀ : ℕ → ℕ} {outMem : Fin m → (ℕ → ℕ)} (e : Fin m' ≃ Fin m)
    (hS : S ≤ S') (h : FragSpec f w FP memBound mem₀ S m outMem) :
    FragSpec f w FP memBound mem₀ S' m' (fun i => outMem (e i)) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, fun i a => h.1.2.2.2.2 (e i) a⟩, ?_⟩
  intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
  have hrun := h.2 prog base hcode st₀ S_rem T_tot
    (fun j => m_rem (e.symm j)) (fun j k => out_rem (e.symm j) k)
    hh hpc hr7 hmem0 (by omega)
    (fun j st₁ T' hh₁ hpc₁ hr7₁ hmem₁ hge₁ hT' =>
      hcont (e.symm j) st₁ T' hh₁ hpc₁ hr7₁
        (by simpa [Equiv.apply_symm_apply] using hmem₁) hge₁ hT')
  let eTot : Fin (∑ j : Fin m, m_rem (e.symm j)) ≃ Fin (∑ i : Fin m', m_rem i) :=
    ((finSigmaFinEquiv (n := fun j => m_rem (e.symm j))).symm.trans
      (Equiv.sigmaCongr e.symm (fun _ => Equiv.refl _))).trans
      (finSigmaFinEquiv (n := m_rem))
  refine runSpec_congr_equiv eTot (fun idx a _ => ?_) hrun
  dsimp only [eTot, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Clause (2): output memory invariant. -/
private lemma spec_mem_inv {f : Frag} {w FP memBound S m : ℕ}
    {mem₀ : ℕ → ℕ} {outMem : Fin m → (ℕ → ℕ)}
    (h : FragSpec f w FP memBound mem₀ S m outMem) :
    ∀ i a, (a < memBound → outMem i a < 2 ^ w) ∧ (memBound ≤ a → outMem i a = mem₀ a) :=
  h.1.2.2.2.2

/-- Nested sigma reindexing shared by `fSeq` and `fWhileLt`. -/
private noncomputable def equivNestedSigma {m₁ : ℕ} {m₂ : Fin m₁ → ℕ}
    (m_rem : Fin (∑ i : Fin m₁, m₂ i) → ℕ) :
    Fin (∑ i : Fin m₁, ∑ j : Fin (m₂ i), m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩)) ≃
    Fin (∑ idx : Fin (∑ i : Fin m₁, m₂ i), m_rem idx) :=
  let e1 := (finSigmaFinEquiv (n := fun i : Fin m₁ =>
    ∑ j : Fin (m₂ i), m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))).symm
  let e2 := Equiv.sigmaCongrRight fun i : Fin m₁ =>
    (finSigmaFinEquiv (n := fun j : Fin (m₂ i) => m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))).symm
  let e3 : (Σ i : Fin m₁, Σ j : Fin (m₂ i), Fin (m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))) ≃
      (Σ p : Σ i : Fin m₁, Fin (m₂ i), Fin (m_rem (finSigmaFinEquiv (n := m₂) p))) :=
    ⟨fun ⟨i, ⟨j, k⟩⟩ => ⟨⟨i, j⟩, k⟩, fun ⟨⟨i, j⟩, k⟩ => ⟨i, ⟨j, k⟩⟩,
     fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  let e4 : (Σ p : Σ i : Fin m₁, Fin (m₂ i), Fin (m_rem (finSigmaFinEquiv (n := m₂) p))) ≃
      (Σ idx : Fin (∑ i : Fin m₁, m₂ i), Fin (m_rem idx)) :=
    Equiv.sigmaCongr (β₂ := fun idx => Fin (m_rem idx)) (finSigmaFinEquiv (n := m₂)) (fun _ => Equiv.refl _)
  (((e1.trans e2).trans e3).trans e4).trans (finSigmaFinEquiv (n := m_rem))

private lemma equivNestedSigma_out {m₁ : ℕ} {m₂ : Fin m₁ → ℕ}
    {m_rem : Fin (∑ i : Fin m₁, m₂ i) → ℕ}
    (out_rem : ∀ idx : Fin (∑ i : Fin m₁, m₂ i), Fin (m_rem idx) → (ℕ → ℕ))
    (idx : Fin (∑ i : Fin m₁, ∑ j : Fin (m₂ i), m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))) :
    (let p₁ := (finSigmaFinEquiv (n := fun i : Fin m₁ =>
        ∑ j : Fin (m₂ i), m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))).symm idx
     let p₂ := (finSigmaFinEquiv (n := fun j : Fin (m₂ p₁.1) =>
        m_rem (finSigmaFinEquiv (n := m₂) ⟨p₁.1, j⟩))).symm p₁.2
     out_rem (finSigmaFinEquiv (n := m₂) ⟨p₁.1, p₂.1⟩) p₂.2) =
    (let q := (finSigmaFinEquiv (n := m_rem)).symm (equivNestedSigma m_rem idx)
     out_rem q.1 q.2) := by
  dsimp only [equivNestedSigma, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Clause (4): `fSeq f₁ f₂`. -/
private def fSeq (f₁ f₂ : Frag) : Frag where
  len := f₁.len + f₂.len
  emit := fun base => f₁.emit base ++ f₂.emit (base + f₁.len)
  len_eq := fun base => by simp [f₁.len_eq, f₂.len_eq]

private lemma spec_fSeq {f₁ f₂ : Frag} {w FP memBound S₁ S₂ m₁ : ℕ}
    {mem₀ : ℕ → ℕ} {out₁ : Fin m₁ → (ℕ → ℕ)}
    {m₂ : Fin m₁ → ℕ} {out₂ : ∀ i : Fin m₁, Fin (m₂ i) → (ℕ → ℕ)}
    (h₁ : FragSpec f₁ w FP memBound mem₀ S₁ m₁ out₁)
    (h₂ : ∀ i : Fin m₁, FragSpec f₂ w FP memBound (out₁ i) S₂ (m₂ i) (out₂ i)) :
    FragSpec (fSeq f₁ f₂) w FP memBound mem₀ (S₁ + S₂) (∑ i : Fin m₁, m₂ i)
      (fun idx =>
        let p := (finSigmaFinEquiv (n := m₂)).symm idx
        out₂ p.1 p.2) := by
  refine ⟨⟨h₁.1.1, h₁.1.2.1, h₁.1.2.2.1, h₁.1.2.2.2.1, fun idx a => ?_⟩, ?_⟩
  · let p := (finSigmaFinEquiv (n := m₂)).symm idx
    exact ⟨fun ha => ((h₂ p.1).1.2.2.2.2 p.2 a).1 ha,
      fun ha => (((h₂ p.1).1.2.2.2.2 p.2 a).2 ha).trans ((h₁.1.2.2.2.2 p.1 a).2 ha)⟩
  · intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
    have hraw := (codeAt_iff_raw prog base (fSeq f₁ f₂)).mp hcode
    dsimp only [fSeq] at hraw
    have hcode₁ : CodeAt prog base f₁ := (codeAt_iff_raw prog base f₁).mpr (rawCodeAt_append_left hraw)
    have hcode₂ : CodeAt prog (base + f₁.len) f₂ :=
      (codeAt_iff_raw prog (base + f₁.len) f₂).mpr (by simpa [f₁.len_eq] using rawCodeAt_append_right hraw)
    let m_mid : Fin m₁ → ℕ := fun i =>
      ∑ j : Fin (m₂ i), m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩)
    let out_mid : ∀ i : Fin m₁, Fin (m_mid i) → (ℕ → ℕ) := fun i idx₂ =>
      let p₂ := (finSigmaFinEquiv (n := fun j : Fin (m₂ i) =>
        m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))).symm idx₂
      out_rem (finSigmaFinEquiv (n := m₂) ⟨i, p₂.1⟩) p₂.2
    have hrun := h₁.2 prog base hcode₁ st₀ (S₂ + S_rem) T_tot m_mid out_mid
      hh hpc hr7 hmem0 (by omega) (fun i st₁ T' hh₁ hpc₁ hr7₁ hmem₁ hge₁ hT' => ?_)
    · refine runSpec_congr_equiv (equivNestedSigma m_rem) (fun idx a _ => ?_) hrun
      exact congrFun (equivNestedSigma_out out_rem idx) a
    · have hrun₂ := (h₂ i).2 prog (base + f₁.len) hcode₂ st₁ S_rem T'
        (fun j => m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))
        (fun j k => out_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩) k)
        hh₁ hpc₁ hr7₁ hmem₁ hT'
        (fun j st₂ T'' hh₂ hpc₂ hr7₂ hmem₂ hge₂ hT'' =>
          runSpec_congr_origMem (fun a ha => (hge₁ a ha).symm)
            (hcont (finSigmaFinEquiv (n := m₂) ⟨i, j⟩) st₂ T'' hh₂
              (by simpa [fSeq, Nat.add_assoc] using hpc₂) hr7₂
              (fun a ha => by
                have hs := Equiv.symm_apply_apply (finSigmaFinEquiv (n := m₂)) ⟨i, j⟩
                dsimp only; rw [hs]; exact hmem₂ a ha)
              (fun a ha => (hge₂ a ha).trans (hge₁ a ha)) hT''))
      exact runSpec_congr_origMem hge₁ hrun₂

/-- Clause (21): `fIfLt a b f₁ f₂`. -/
private def fIfLt (a b : ℕ) (f₁ f₂ : Frag) : Frag where
  len := 7 + f₂.len + 3 + f₁.len
  emit := fun base =>
    emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
    [.branchLt 0 1 (base + 7 + f₂.len + 3)] ++
    f₂.emit (base + 7) ++
    emitJump 0 1 (base + 7 + f₂.len + 3 + f₁.len) ++
    f₁.emit (base + 7 + f₂.len + 3)
  len_eq := fun base => by
    simp only [emitLoadVar, emitJump, List.length_append, List.length_cons, List.length_nil,
      f₁.len_eq, f₂.len_eq]

private lemma spec_fIfLt {a b w FP memBound S₁ S₂ m₁ m₂ : ℕ} {f₁ f₂ : Frag}
    {mem₀ : ℕ → ℕ} {out₁ : Fin m₁ → (ℕ → ℕ)} {out₂ : Fin m₂ → (ℕ → ℕ)}
    (hw : 1 ≤ w) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w)
    (hf₁ : mem₀ (FP + a) < mem₀ (FP + b) → FragSpec f₁ w FP memBound mem₀ S₁ m₁ out₁)
    (hf₂ : ¬(mem₀ (FP + a) < mem₀ (FP + b)) → FragSpec f₂ w FP memBound mem₀ S₂ m₂ out₂) :
    if _h : mem₀ (FP + a) < mem₀ (FP + b) then
      FragSpec (fIfLt a b f₁ f₂) w FP memBound mem₀ (S₁ + 15) m₁ out₁
    else
      FragSpec (fIfLt a b f₁ f₂) w FP memBound mem₀ (S₂ + 15) m₂ out₂ := by
  split_ifs with hlt
  · have h1 := hf₁ hlt
    refine ⟨h1.1, ?_⟩
    intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
    have hraw := (codeAt_iff_raw prog base (fIfLt a b f₁ f₂)).mp hcode
    dsimp only [fIfLt] at hraw
    have hP0 := rawCodeAt_append_left hraw
    have hF1 := rawCodeAt_append_right hraw
    have hP1 := rawCodeAt_append_left hP0
    have hP2 := rawCodeAt_append_left hP1
    have hP3 := rawCodeAt_append_left hP2
    have hBr := rawCodeAt_append_right hP2
    have d0 := detExec_loadVar (rawCodeAt_append_left hP3) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hP3)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with pc := base + 6
                 regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have hbr0 := hBr 0 (by simp)
    simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, Nat.add_zero] at hbr0
    have htk : (st2.regs 0).toNat < (st2.regs 1).toNat := by
      have hr0 : st2.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) := by simp [st2, st1, hmem0 _ ha]
      have hr1 : st2.regs 1 = BitVec.ofNat w (mem₀ (FP + b)) := by simp [st2, st1, hmem0 _ hb]
      rw [hr0, hr1, bv_toNat_ofNat_lt (hMem₀ _ ha), bv_toNat_ofNat_lt (hMem₀ _ hb)]; exact hlt
    let st3 : RAMState w := { st2 with pc := base + 7 + f₂.len + 3 }
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st2) hh (by simpa [st2] using hbr0))
        (ramState_ext (by dsimp [st2, st3]; rw [if_pos htk]) rfl rfl rfl rfl)
    have hcode₁ : CodeAt prog (base + 7 + f₂.len + 3) f₁ := by
      refine (codeAt_iff_raw prog (base + 7 + f₂.len + 3) f₁).mpr ?_
      have hlen : (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
          [RAMInstr.branchLt 0 1 (base + 7 + f₂.len + 3)] ++ f₂.emit (base + 7) ++
          emitJump 0 1 (base + 7 + f₂.len + 3 + f₁.len)).length = 7 + f₂.len + 3 := by
        simp only [emitLoadVar, emitJump, List.length_append, List.length_cons, List.length_nil, f₂.len_eq]
      have heq : base + (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
          [RAMInstr.branchLt 0 1 (base + 7 + f₂.len + 3)] ++ f₂.emit (base + 7) ++
          emitJump 0 1 (base + 7 + f₂.len + 3 + f₁.len)).length = base + 7 + f₂.len + 3 := by omega
      rw [heq] at hF1
      exact hF1
    have hrun₁ := h1.2 prog (base + 7 + f₂.len + 3) hcode₁ st3 S_rem (T_tot - 7) m_rem out_rem
      hh rfl (by simp [st3, st2, st1, hr7]) (fun i hi => hmem0 i hi) (by omega)
      (fun i stE T' hhE hpcE hr7E hmemE hgeE hT' =>
        hcont i stE T' hhE (by dsimp [fIfLt]; omega) hr7E hmemE hgeE hT')
    exact cps_prepend_det (by omega) (detExec_trans (detExec_trans d0 d1') d2') hrun₁
  · have h2 := hf₂ hlt
    refine ⟨h2.1, ?_⟩
    intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
    have hraw := (codeAt_iff_raw prog base (fIfLt a b f₁ f₂)).mp hcode
    dsimp only [fIfLt] at hraw
    have hP0 := rawCodeAt_append_left hraw
    have hP1 := rawCodeAt_append_left hP0
    have hJmp := rawCodeAt_append_right hP0
    have hP2 := rawCodeAt_append_left hP1
    have hF2 := rawCodeAt_append_right hP1
    have hP3 := rawCodeAt_append_left hP2
    have hBr := rawCodeAt_append_right hP2
    have d0 := detExec_loadVar (rawCodeAt_append_left hP3) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hP3)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with pc := base + 6
                 regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have hbr0 := hBr 0 (by simp)
    simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, Nat.add_zero] at hbr0
    have hnt : ¬((st2.regs 0).toNat < (st2.regs 1).toNat) := by
      have hr0 : st2.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) := by simp [st2, st1, hmem0 _ ha]
      have hr1 : st2.regs 1 = BitVec.ofNat w (mem₀ (FP + b)) := by simp [st2, st1, hmem0 _ hb]
      rw [hr0, hr1, bv_toNat_ofNat_lt (hMem₀ _ ha), bv_toNat_ofNat_lt (hMem₀ _ hb)]; exact hlt
    let st3 : RAMState w := { st2 with pc := base + 7 }
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st2) hh (by simpa [st2] using hbr0))
        (ramState_ext (by dsimp [st2, st3]; rw [if_neg hnt]) rfl rfl rfl rfl)
    have hcode₂ : CodeAt prog (base + 7) f₂ := by
      refine (codeAt_iff_raw prog (base + 7) f₂).mpr ?_
      have hlen : (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
          [RAMInstr.branchLt 0 1 (base + 7 + f₂.len + 3)]).length = 7 := by
        simp [emitLoadVar]
      have heq : base + (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
          [RAMInstr.branchLt 0 1 (base + 7 + f₂.len + 3)]).length = base + 7 := by omega
      exact heq ▸ hF2
    have hJmp' : RawCodeAt prog (base + 7 + f₂.len) (emitJump 0 1 (base + 7 + f₂.len + 3 + f₁.len)) := by
      have hlen : (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
          [RAMInstr.branchLt 0 1 (base + 7 + f₂.len + 3)] ++ f₂.emit (base + 7)).length = 7 + f₂.len := by
        simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil, f₂.len_eq]
      have heq : base + (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
          [RAMInstr.branchLt 0 1 (base + 7 + f₂.len + 3)] ++ f₂.emit (base + 7)).length = base + 7 + f₂.len := by omega
      exact heq ▸ hJmp
    have hrun₂ := h2.2 prog (base + 7) hcode₂ st3 (3 + S_rem) (T_tot - 7) m_rem out_rem
      hh rfl (by simp [st3, st2, st1, hr7]) (fun i hi => hmem0 i hi) (by omega)
      (fun i stM T' hhM hpcM hr7M hmemM hgeM hT' => by
        have dJ := detExec_jump (memBound := memBound) (st := stM) hJmp' hw (by decide) hhM hpcM
        have hspecE := hcont i
          { stM with pc := base + 7 + f₂.len + 3 + f₁.len
                     regs := Function.update (Function.update stM.regs 0 (BitVec.ofNat w 0)) 1 (BitVec.ofNat w 1) }
          (T' - 3) hhM (by dsimp [fIfLt]; omega) (by simp [hr7M]) hmemM hgeM (by omega)
        exact cps_prepend_det (by omega) dJ hspecE)
    exact cps_prepend_det (by omega) (detExec_trans (detExec_trans d0 d1') d2') hrun₂

/-- Clause (22): `fWhileLt a b body`. -/
private def fWhileLt (a b : ℕ) (body : Frag) : Frag where
  len := 10 + body.len + 3
  emit := fun base =>
    emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++
    [.branchLt 0 1 (base + 10)] ++
    emitJump 0 1 (base + 10 + body.len + 3) ++
    body.emit (base + 10) ++
    emitJump 0 1 base
  len_eq := fun base => by
    simp only [emitLoadVar, emitJump, List.length_append, List.length_cons, List.length_nil,
      body.len_eq]

private lemma spec_fWhileLt_exit {a b w FP memBound : ℕ} {body : Frag} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w)
    (hnt : ¬(mem₀ (FP + a) < mem₀ (FP + b))) :
    FragSpec (fWhileLt a b body) w FP memBound mem₀ 15 1 (fun _ => mem₀) := by
  refine fragSpec_of_det hw (by omega) hMB hMem₀ (fun i => ⟨hMem₀ i, fun _ => rfl⟩) ?_
  intro prog base hcode st₀ hh hpc hr7 hmem0
  have hraw := (codeAt_iff_raw prog base (fWhileLt a b body)).mp hcode
  dsimp only [fWhileLt] at hraw
  have hP0 := rawCodeAt_append_left hraw
  have hP1 := rawCodeAt_append_left hP0
  have hP2 := rawCodeAt_append_left hP1
  have hJmp := rawCodeAt_append_right hP1
  have hP3 := rawCodeAt_append_left hP2
  have hBr := rawCodeAt_append_right hP2
  have d0 := detExec_loadVar (rawCodeAt_append_left hP3) (by decide) hMB ha hh hpc hr7
  let st1 : RAMState w :=
    { st₀ with pc := base + 3
               regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
  have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hP3)
    (by decide) hMB hb hh rfl (by simp [st1, hr7])
  let st2 : RAMState w :=
    { st1 with pc := base + 6
               regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
  have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
  have hbr0 := hBr 0 (by simp)
  simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
    List.getElem_cons_zero, Nat.add_zero] at hbr0
  have hnt2 : ¬((st2.regs 0).toNat < (st2.regs 1).toNat) := by
    have hr0 : st2.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) := by simp [st2, st1, hmem0 _ ha]
    have hr1 : st2.regs 1 = BitVec.ofNat w (mem₀ (FP + b)) := by simp [st2, st1, hmem0 _ hb]
    rw [hr0, hr1, bv_toNat_ofNat_lt (hMem₀ _ ha), bv_toNat_ofNat_lt (hMem₀ _ hb)]; exact hnt
  let st3 : RAMState w := { st2 with pc := base + 7 }
  have d2' : DetExec prog memBound 1 st2 st3 :=
    detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st2) hh (by simpa [st2] using hbr0))
      (ramState_ext (by dsimp [st2, st3]; rw [if_neg hnt2]) rfl rfl rfl rfl)
  have hJmp' : RawCodeAt prog (base + 7) (emitJump 0 1 (base + 10 + body.len + 3)) := by
    have hlen : (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [RAMInstr.branchLt 0 1 (base + 10)]).length = 7 := by
      simp [emitLoadVar]
    have heq : base + (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [RAMInstr.branchLt 0 1 (base + 10)]).length = base + 7 := by omega
    exact heq ▸ hJmp
  have dJ := detExec_jump (memBound := memBound) (st := st3) hJmp' hw (by decide) hh rfl
  exact ⟨3 + 3 + 1 + 3, _, by omega, detExec_trans (detExec_trans (detExec_trans d0 d1') d2') dJ,
    hh, by dsimp [fWhileLt]; omega, by simp [st3, st2, st1, hr7], hmem0⟩

private lemma spec_fWhileLt_step {a b w FP memBound S₁ S₂ m₁ : ℕ} {body : Frag}
    {mem₀ : ℕ → ℕ} {out₁ : Fin m₁ → (ℕ → ℕ)}
    {m₂ : Fin m₁ → ℕ} {out₂ : ∀ i : Fin m₁, Fin (m₂ i) → (ℕ → ℕ)}
    (hw : 1 ≤ w) (ha : FP + a < memBound) (hb : FP + b < memBound)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w)
    (hlt : mem₀ (FP + a) < mem₀ (FP + b))
    (hBody : FragSpec body w FP memBound mem₀ S₁ m₁ out₁)
    (hRec : ∀ i : Fin m₁, FragSpec (fWhileLt a b body) w FP memBound (out₁ i) S₂ (m₂ i) (out₂ i)) :
    FragSpec (fWhileLt a b body) w FP memBound mem₀ (15 + S₁ + S₂) (∑ i : Fin m₁, m₂ i)
      (fun idx =>
        let p := (finSigmaFinEquiv (n := m₂)).symm idx
        out₂ p.1 p.2) := by
  refine ⟨⟨hw, by omega, hMB, hMem₀, fun idx a' => ?_⟩, ?_⟩
  · let p := (finSigmaFinEquiv (n := m₂)).symm idx
    exact ⟨fun ha' => ((hRec p.1).1.2.2.2.2 p.2 a').1 ha',
      fun ha' => (((hRec p.1).1.2.2.2.2 p.2 a').2 ha').trans ((hBody.1.2.2.2.2 p.1 a').2 ha')⟩
  · intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
    have hraw := (codeAt_iff_raw prog base (fWhileLt a b body)).mp hcode
    dsimp only [fWhileLt] at hraw
    have hP0 := rawCodeAt_append_left hraw
    have hBack := rawCodeAt_append_right hraw
    have hP1 := rawCodeAt_append_left hP0
    have hBodyCode := rawCodeAt_append_right hP0
    have hP2 := rawCodeAt_append_left hP1
    have hP3 := rawCodeAt_append_left hP2
    have hBr := rawCodeAt_append_right hP2
    have d0 := detExec_loadVar (rawCodeAt_append_left hP3) (by decide) hMB ha hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + a))) 0 (st₀.mem (FP + a)) }
    have d1 := detExec_loadVar (st := st1) (by simpa [emitLoadVar] using rawCodeAt_append_right hP3)
      (by decide) hMB hb hh rfl (by simp [st1, hr7])
    let st2 : RAMState w :=
      { st1 with pc := base + 6
                 regs := Function.update (Function.update st1.regs 6 (BitVec.ofNat w (FP + b))) 1 (st1.mem (FP + b)) }
    have d1' : DetExec prog memBound 3 st1 st2 := detExec_eq_right d1 (ramState_ext rfl rfl rfl rfl rfl)
    have hbr0 := hBr 0 (by simp)
    simp only [emitLoadVar, List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, Nat.add_zero] at hbr0
    have htk : (st2.regs 0).toNat < (st2.regs 1).toNat := by
      have hr0 : st2.regs 0 = BitVec.ofNat w (mem₀ (FP + a)) := by simp [st2, st1, hmem0 _ ha]
      have hr1 : st2.regs 1 = BitVec.ofNat w (mem₀ (FP + b)) := by simp [st2, st1, hmem0 _ hb]
      rw [hr0, hr1, bv_toNat_ofNat_lt (hMem₀ _ ha), bv_toNat_ofNat_lt (hMem₀ _ hb)]; exact hlt
    let st3 : RAMState w := { st2 with pc := base + 10 }
    have d2' : DetExec prog memBound 1 st2 st3 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st2) hh (by simpa [st2] using hbr0))
        (ramState_ext (by dsimp [st2, st3]; rw [if_pos htk]) rfl rfl rfl rfl)
    have hcodeB : CodeAt prog (base + 10) body := by
      refine (codeAt_iff_raw prog (base + 10) body).mpr ?_
      have hlen : (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [RAMInstr.branchLt 0 1 (base + 10)] ++
          emitJump 0 1 (base + 10 + body.len + 3)).length = 10 := by
        simp [emitLoadVar, emitJump]
      have heq : base + (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [RAMInstr.branchLt 0 1 (base + 10)] ++
          emitJump 0 1 (base + 10 + body.len + 3)).length = base + 10 := by omega
      exact heq ▸ hBodyCode
    have hBack' : RawCodeAt prog (base + 10 + body.len) (emitJump 0 1 base) := by
      have hlen : (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [RAMInstr.branchLt 0 1 (base + 10)] ++
          emitJump 0 1 (base + 10 + body.len + 3) ++ body.emit (base + 10)).length = 10 + body.len := by
        simp only [emitLoadVar, emitJump, List.length_append, List.length_cons, List.length_nil, body.len_eq]
      have heq : base + (emitLoadVar 6 0 a ++ emitLoadVar 6 1 b ++ [RAMInstr.branchLt 0 1 (base + 10)] ++
          emitJump 0 1 (base + 10 + body.len + 3) ++ body.emit (base + 10)).length = base + 10 + body.len := by omega
      exact heq ▸ hBack
    let m_mid : Fin m₁ → ℕ := fun i =>
      ∑ j : Fin (m₂ i), m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩)
    let out_mid : ∀ i : Fin m₁, Fin (m_mid i) → (ℕ → ℕ) := fun i idx₂ =>
      let p₂ := (finSigmaFinEquiv (n := fun j : Fin (m₂ i) =>
        m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))).symm idx₂
      out_rem (finSigmaFinEquiv (n := m₂) ⟨i, p₂.1⟩) p₂.2
    have hrunB := hBody.2 prog (base + 10) hcodeB st3 (3 + S₂ + S_rem) (T_tot - 7) m_mid out_mid
      hh rfl (by simp [st3, st2, st1, hr7]) hmem0 (by omega)
      (fun i stM T' hhM hpcM hr7M hmemM hgeM hT' => by
        have dJ := detExec_jump (memBound := memBound) (st := stM) hBack' hw (by decide) hhM hpcM
        let stLoop : RAMState w :=
          { stM with pc := base
                     regs := Function.update (Function.update stM.regs 0 (BitVec.ofNat w 0)) 1 (BitVec.ofNat w 1) }
        have hrunRec := (hRec i).2 prog base hcode stLoop S_rem (T' - 3)
          (fun j => m_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩))
          (fun j k => out_rem (finSigmaFinEquiv (n := m₂) ⟨i, j⟩) k)
          hhM rfl (by simp [stLoop, hr7M]) hmemM (by omega)
          (fun j stE T'' hhE hpcE hr7E hmemE hgeE hT'' =>
            runSpec_congr_origMem (fun a' ha' => (hgeM a' ha').symm)
              (hcont (finSigmaFinEquiv (n := m₂) ⟨i, j⟩) stE T'' hhE hpcE hr7E
                (fun a' ha' => by
                  have hs := Equiv.symm_apply_apply (finSigmaFinEquiv (n := m₂)) ⟨i, j⟩
                  dsimp only; rw [hs]; exact hmemE a' ha')
                (fun a' ha' => (hgeE a' ha').trans (hgeM a' ha')) hT''))
        exact cps_prepend_det (by omega) dJ (runSpec_congr_origMem hgeM hrunRec))
    have hrunAll := cps_prepend_det (by omega) (detExec_trans (detExec_trans d0 d1') d2') hrunB
    refine runSpec_congr_equiv (equivNestedSigma m_rem) (fun idx a' _ => ?_) hrunAll
    exact congrFun (equivNestedSigma_out out_rem idx) a'

/-- Clause (23): `fGuessRange dst boundVar`. -/
private def fGuessLoop (L dst : ℕ) : List RAMInstr :=
  [ .branchLt 3 1 (L + 7),
    .branchLt 4 1 (L + 3),
    .haltReject ] ++
  emitStoreVar 6 4 dst ++
  [ .branchLt 0 2 (L + 12),
    .guessBit 5,
    .add 4 4 4,
    .add 4 4 5,
    .add 3 3 3,
    .branchLt 0 2 L ]

private def fGuessRange (dst boundVar : ℕ) : Frag where
  len := 19
  emit := fun base =>
    emitLoadVar 6 1 boundVar ++
    [.loadImm 3 1, .loadImm 4 0, .loadImm 0 0, .loadImm 2 1] ++
    fGuessLoop (base + 7) dst
  len_eq := fun _ => rfl

private lemma cps_fGuessLoop {w FP memBound L dst b : ℕ} {prog : RAMProgram}
    {origMem : ℕ → BitVec w} {mem₀ : ℕ → ℕ}
    (_hw : 1 ≤ w) (hdst : FP + dst < memBound) (hMB : memBound < 2 ^ w)
    (hb1 : 1 ≤ b) (hb2 : 2 * b < 2 ^ w)
    (hcode : RawCodeAt prog L (fGuessLoop L dst))
    (S_rem : ℕ) (m_rem : Fin b → ℕ) (out_rem : ∀ i : Fin b, Fin (m_rem i) → (ℕ → ℕ))
    (hcont : ∀ (i : Fin b) (st₁ : RAMState w) (T' : ℕ),
      st₁.halted = false → st₁.pc = L + 12 → st₁.regs 7 = BitVec.ofNat w FP →
      (∀ a, a < memBound → st₁.mem a = BitVec.ofNat w (Function.update mem₀ (FP + dst) i.1 a)) →
      (∀ a, memBound ≤ a → st₁.mem a = origMem a) →
      S_rem ≤ T' →
      RunSpec prog memBound origMem T' st₁ (m_rem i) (out_rem i)) :
    ∀ (d k acc T : ℕ) (st : RAMState w),
      k + d = Nat.clog 2 b →
      acc < 2 ^ k →
      6 * d + 6 + S_rem ≤ T →
      st.halted = false → st.pc = L →
      st.regs 0 = BitVec.ofNat w 0 →
      st.regs 1 = BitVec.ofNat w b →
      st.regs 2 = BitVec.ofNat w 1 →
      st.regs 3 = BitVec.ofNat w (2 ^ k) →
      st.regs 4 = BitVec.ofNat w acc →
      st.regs 7 = BitVec.ofNat w FP →
      (∀ a, a < memBound → st.mem a = BitVec.ofNat w (mem₀ a)) →
      (∀ a, memBound ≤ a → st.mem a = origMem a) →
      let lo := min b (acc * 2 ^ d)
      let hi := min b ((acc + 1) * 2 ^ d)
      RunSpec prog memBound origMem T st
        (∑ j : Fin (hi - lo), m_rem ⟨lo + j.1, by omega⟩)
        (fun idx =>
          let p := (finSigmaFinEquiv (n := fun j : Fin (hi - lo) =>
            m_rem ⟨lo + j.1, by omega⟩)).symm idx
          out_rem ⟨lo + p.1.1, by omega⟩ p.2) := by
  have h1w : 1 < 2 ^ w := by omega
  have h01 : (BitVec.ofNat w 0).toNat < (BitVec.ofNat w 1).toNat := by
    rw [bv_toNat_ofNat_lt (Nat.two_pow_pos w), bv_toNat_ofNat_lt h1w]; omega
  have hb_lt : b < 2 ^ w := by omega
  have hpow_clog_lt : 2 ^ Nat.clog 2 b < 2 ^ w := by
    by_cases hb1' : b = 1
    · subst hb1'; simpa using h1w
    · have h1 : 1 ≤ Nat.clog 2 b := by
        have hle := Nat.le_pow_clog (by omega : 1 < 2) b
        by_contra h0; have hc0 : Nat.clog 2 b = 0 := by omega
        rw [hc0] at hle; omega
      have hpred : 2 ^ (Nat.clog 2 b - 1) < b := by
        have hlt : Nat.clog 2 b - 1 < Nat.clog 2 b := by omega
        exact Nat.lt_of_not_ge (fun hge => Nat.not_le.mpr hlt ((Nat.clog_le_iff_le_pow (by omega)).mpr hge))
      have h2 : 2 ^ Nat.clog 2 b = 2 * 2 ^ (Nat.clog 2 b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
      omega
  have hc : ∀ i (hi : i < 12), prog[L + i]? = some ((fGuessLoop L dst)[i]'(by simpa [fGuessLoop, emitStoreVar] using hi)) :=
    fun i hi => hcode i (by simpa [fGuessLoop, emitStoreVar] using hi)
  have hStoreCode : RawCodeAt prog (L + 3) (emitStoreVar 6 4 dst) := by
    have hcode' := hcode
    dsimp only [fGuessLoop] at hcode'
    have hP0 := rawCodeAt_append_left hcode'
    have hS := rawCodeAt_append_right hP0
    simpa using hS
  intro d
  induction d with
  | zero =>
    intro k acc T st hkd hacc hT hh hpc hr0 hr1 hr2 hr3 hr4 hr7 hmem0 hge0
    have hk : k = Nat.clog 2 b := by omega
    subst hk
    have h2k_lt : 2 ^ Nat.clog 2 b < 2 ^ w := hpow_clog_lt
    have hacc_lt : acc < 2 ^ w := Nat.lt_trans hacc h2k_lt
    have hge_b : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by omega : 1 < 2) b
    have hnt0 : ¬((st.regs 3).toNat < (st.regs 1).toNat) := by
      rw [hr3, hr1, bv_toNat_ofNat_lt h2k_lt, bv_toNat_ofNat_lt hb_lt]; omega
    let st1 : RAMState w := { st with pc := L + 1 }
    have d0' : DetExec prog memBound 1 st st1 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fGuessLoop] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st1]; rw [if_neg hnt0, hpc]) rfl rfl rfl rfl)
    by_cases hlt : acc < b
    · have hlo : min b (acc * 2 ^ 0) = acc := by simp; omega
      have hhi : min b ((acc + 1) * 2 ^ 0) = acc + 1 := by simp; omega
      have htk1 : (st1.regs 4).toNat < (st1.regs 1).toNat := by
        dsimp only [st1]; rw [hr4, hr1, bv_toNat_ofNat_lt hacc_lt, bv_toNat_ofNat_lt hb_lt]; exact hlt
      let st3 : RAMState w := { st with pc := L + 3 }
      have d1' : DetExec prog memBound 1 st1 st3 :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fGuessLoop] using hc 1 (by omega)))
          (ramState_ext (by dsimp [st1, st3]; rw [if_pos htk1]) rfl rfl rfl rfl)
      have dS := detExec_storeVar (st := st3) hStoreCode (by decide) (by decide) hMB hdst hh rfl hr7
      let st6 : RAMState w :=
        { st with pc := L + 6
                  regs := Function.update st.regs 6 (BitVec.ofNat w (FP + dst))
                  mem := Function.update st.mem (FP + dst) (st.regs 4) }
      have dS' : DetExec prog memBound 3 st3 st6 := detExec_eq_right dS (ramState_ext rfl rfl rfl rfl rfl)
      have htk6 : (st6.regs 0).toNat < (st6.regs 2).toNat := by
        have h60 : st6.regs 0 = BitVec.ofNat w 0 := by simp [st6, hr0]
        have h62 : st6.regs 2 = BitVec.ofNat w 1 := by simp [st6, hr2]
        rw [h60, h62]; exact h01
      let stE : RAMState w := { st6 with pc := L + 12 }
      have d6' : DetExec prog memBound 1 st6 stE :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st6) hh (by simpa [st6, fGuessLoop, emitStoreVar] using hc 6 (by omega)))
          (ramState_ext (by dsimp [st6, stE]; rw [if_pos htk6]) rfl rfl rfl rfl)
      have dAll := detExec_trans (detExec_trans (detExec_trans d0' d1') dS') d6'
      have hspecE := hcont ⟨acc, hlt⟩ stE (T - 6) hh rfl (by simp [stE, st6, hr7])
        (fun a ha => by
          by_cases heq : a = FP + dst
          · subst heq; simp [stE, st6, hr4]
          · simp [stE, st6, heq, hmem0 a ha])
        (fun a ha => by simp [stE, st6, show a ≠ FP + dst by omega, hge0 a ha])
        (by omega)
      have hrun := cps_prepend_det (by omega) dAll hspecE
      let hi := min b ((acc + 1) * 2 ^ 0)
      let lo := min b (acc * 2 ^ 0)
      have hdiff : hi - lo = 1 := by dsimp [hi, lo]; omega
      let eIdx : Fin 1 ≃ Fin (hi - lo) := finCongr hdiff.symm
      have hEq : (⟨lo + (eIdx 0).1, by omega⟩ : Fin b) = ⟨acc, hlt⟩ := Fin.ext (by dsimp [eIdx, lo]; omega)
      let e1 : Fin (m_rem ⟨acc, hlt⟩) ≃ Fin (∑ j : Fin (hi - lo), m_rem ⟨lo + j.1, by omega⟩) :=
        ((finCongr (congrArg m_rem hEq.symm)).trans
          (Equiv.uniqueSigma (fun j : Fin 1 => Fin (m_rem ⟨lo + (eIdx j).1, by omega⟩))).symm).trans
          ((Equiv.sigmaCongr (β₂ := fun j : Fin (hi - lo) => Fin (m_rem ⟨lo + j.1, by omega⟩)) eIdx (fun _ => Equiv.refl _)).trans
            (finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩)))
      refine runSpec_congr_equiv e1 (fun k a _ => ?_) hrun
      have hsym : (finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩)).symm (e1 k) =
          ⟨eIdx 0, (finCongr (congrArg m_rem hEq.symm)) k⟩ := by
        dsimp only [e1, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply]
        rfl
      have hfn := out_rem_sigma_eq (m_rem := m_rem) (out_rem := out_rem) (f := fun j : Fin (hi - lo) => ⟨lo + j.1, by omega⟩) hsym
      rw [congrFun hfn a]
      exact congrFun (out_rem_cast (m_rem := m_rem) (out_rem := out_rem) hEq.symm k).symm a
    · have hnt1 : ¬((st1.regs 4).toNat < (st1.regs 1).toNat) := by
        dsimp only [st1]; rw [hr4, hr1, bv_toNat_ofNat_lt hacc_lt, bv_toNat_ofNat_lt hb_lt]; exact hlt
      let st2 : RAMState w := { st with pc := L + 2 }
      have d1' : DetExec prog memBound 1 st1 st2 :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st1) hh (by simpa [st1, fGuessLoop] using hc 1 (by omega)))
          (ramState_ext (by dsimp [st1, st2]; rw [if_neg hnt1]) rfl rfl rfl rfl)
      have hrej := cps_haltReject (T := T - 2) (origMem := origMem) (st₀ := st2)
        (outMem := Fin.elim0) (by omega) hh (by simpa [st2, fGuessLoop] using hc 2 (by omega)) hge0
      have hrun := cps_prepend_det (by omega) (detExec_trans d0' d1') hrej
      let hi := min b ((acc + 1) * 2 ^ 0)
      let lo := min b (acc * 2 ^ 0)
      have hzero : (∑ j : Fin (hi - lo), m_rem ⟨lo + j.1, by omega⟩) = 0 := by
        have hdiff : hi - lo = 0 := by dsimp [hi, lo]; omega
        rw [Finset.sum_eq_zero]
        intro j; have := j.2; omega
      exact runSpec_congr_equiv (finCongr hzero.symm) (fun idx => Fin.elim0 idx) hrun
  | succ d ih =>
    intro k acc T st hkd hacc hT hh hpc hr0 hr1 hr2 hr3 hr4 hr7 hmem0 hge0
    have hk_lt : k < Nat.clog 2 b := by omega
    have h2k_lt_b : 2 ^ k < b :=
      Nat.lt_of_not_ge (fun hge => Nat.not_le.mpr hk_lt ((Nat.clog_le_iff_le_pow (by omega)).mpr hge))
    have h2k_lt_w : 2 ^ k < 2 ^ w := Nat.lt_trans h2k_lt_b hb_lt
    have h2k1_lt_w : 2 ^ (k + 1) < 2 ^ w := by rw [pow_succ]; omega
    have htk0 : (st.regs 3).toNat < (st.regs 1).toNat := by
      rw [hr3, hr1, bv_toNat_ofNat_lt h2k_lt_w, bv_toNat_ofNat_lt hb_lt]; exact h2k_lt_b
    let st7 : RAMState w := { st with pc := L + 7 }
    have d0' : DetExec prog memBound 1 st st7 :=
      detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st) hh (by simpa [hpc, fGuessLoop] using hc 0 (by omega)))
        (ramState_ext (by dsimp [st7]; rw [if_pos htk0]) rfl rfl rfl rfl)
    -- Helper for the 4 deterministic steps `L+8..L+11` after `guessBit 5` sets `r5 = bit`
    have hbranch : ∀ (bit : ℕ), bit ≤ 1 →
        let stB : RAMState w := { st with pc := L + 8, regs := Function.update st.regs 5 (BitVec.ofNat w bit) }
        let loB := min b ((2 * acc + bit) * 2 ^ d)
        let hiB := min b ((2 * acc + bit + 1) * 2 ^ d)
        RunSpec prog memBound origMem (T - 2) stB
          (∑ j : Fin (hiB - loB), m_rem ⟨loB + j.1, by omega⟩)
          (fun idx =>
            let p := (finSigmaFinEquiv (n := fun j : Fin (hiB - loB) =>
              m_rem ⟨loB + j.1, by omega⟩)).symm idx
            out_rem ⟨loB + p.1.1, by omega⟩ p.2) := by
      intro bit hbit
      let r8 := Function.update st.regs 5 (BitVec.ofNat w bit)
      let st8 : RAMState w := { st with pc := L + 8, regs := r8 }
      let r9 := Function.update r8 4 (BitVec.ofNat w (2 * acc))
      let st9 : RAMState w := { st with pc := L + 9, regs := r9 }
      have d8' : DetExec prog memBound 1 st8 st9 :=
        detExec_eq_right (detExec_add (memBound := memBound) (st := st8) (d := 4) (a := 4) (b := 4)
          hh (by simpa [st8, fGuessLoop, emitStoreVar] using hc 8 (by omega)))
          (ramState_ext rfl (by dsimp [st8, st9, r9, r8]; simp [hr4, bv_add_ofNat, two_mul]) rfl rfl rfl)
      let r10 := Function.update r9 4 (BitVec.ofNat w (2 * acc + bit))
      let st10 : RAMState w := { st with pc := L + 10, regs := r10 }
      have d9' : DetExec prog memBound 1 st9 st10 :=
        detExec_eq_right (detExec_add (memBound := memBound) (st := st9) (d := 4) (a := 4) (b := 5)
          hh (by simpa [st9, fGuessLoop, emitStoreVar] using hc 9 (by omega)))
          (ramState_ext rfl (by dsimp [st9, st10, r10, r9, r8]; simp [bv_add_ofNat]) rfl rfl rfl)
      let r11 := Function.update r10 3 (BitVec.ofNat w (2 ^ (k + 1)))
      let st11 : RAMState w := { st with pc := L + 11, regs := r11 }
      have hpow2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      have d10' : DetExec prog memBound 1 st10 st11 :=
        detExec_eq_right (detExec_add (memBound := memBound) (st := st10) (d := 3) (a := 3) (b := 3)
          hh (by simpa [st10, fGuessLoop, emitStoreVar] using hc 10 (by omega)))
          (ramState_ext rfl (by dsimp [st10, st11, r11, r10, r9, r8]; simp [hr3, bv_add_ofNat, hpow2]) rfl rfl rfl)
      let stNext : RAMState w := { st with pc := L, regs := r11 }
      have htk11 : (st11.regs 0).toNat < (st11.regs 2).toNat := by
        have h0 : st11.regs 0 = BitVec.ofNat w 0 := by simp [st11, r11, r10, r9, r8, hr0]
        have h2 : st11.regs 2 = BitVec.ofNat w 1 := by simp [st11, r11, r10, r9, r8, hr2]
        rw [h0, h2]; exact h01
      have d11' : DetExec prog memBound 1 st11 stNext :=
        detExec_eq_right (detExec_branchLt (memBound := memBound) (st := st11) hh (by simpa [st11, fGuessLoop, emitStoreVar] using hc 11 (by omega)))
          (ramState_ext (by dsimp [st11, stNext]; rw [if_pos htk11]) rfl rfl rfl rfl)
      have hacc' : 2 * acc + bit < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have hrec := ih (k + 1) (2 * acc + bit) (T - 2 - 4) stNext (by omega) hacc' (by omega)
        hh rfl (by simp [stNext, r11, r10, r9, r8, hr0]) (by simp [stNext, r11, r10, r9, r8, hr1])
        (by simp [stNext, r11, r10, r9, r8, hr2]) (by simp [stNext, r11])
        (by simp [stNext, r11, r10]) (by simp [stNext, r11, r10, r9, r8, hr7]) hmem0 hge0
      exact cps_prepend_det (by omega) (detExec_trans (detExec_trans (detExec_trans d8' d9') d10') d11') hrec
    have h0 := hbranch 0 (by omega)
    have h1 := hbranch 1 (by omega)
    have hguess := cps_prepend_guessBit (T := T - 2) (origMem := origMem) (st₀ := st7) (d := 5)
      hh (by simpa [st7, fGuessLoop, emitStoreVar] using hc 7 (by omega))
      (by simpa [st7] using h0) (by simpa [st7] using h1)
    have hT1 : T - 2 + 1 = T - 1 := by omega
    have hrun7 : RunSpec prog memBound origMem (T - 1) st7 _ _ := hT1 ▸ hguess
    have hrun := cps_prepend_det (by omega) d0' hrun7
    -- Reindex `[lo, mid) ⊕ [mid, hi)` to `[lo, hi)`
    let lo := min b (acc * 2 ^ (d + 1))
    let mid := min b ((2 * acc + 1) * 2 ^ d)
    let hi := min b ((acc + 1) * 2 ^ (d + 1))
    have hlo_eq : min b (2 * acc * 2 ^ d) = lo := by
      dsimp only [lo]; congr 1; rw [pow_succ]; ring
    have hmid_eq : min b ((2 * acc + 1) * 2 ^ d) = mid := rfl
    have hhi_eq : min b ((2 * acc + 1 + 1) * 2 ^ d) = hi := by
      dsimp only [hi]; congr 1; rw [pow_succ]; ring
    have hord : lo ≤ mid ∧ mid ≤ hi := by
      dsimp only [lo, mid, hi]
      have h1' : acc * 2 ^ (d + 1) ≤ (2 * acc + 1) * 2 ^ d := by
        have heq : acc * 2 ^ (d + 1) = (2 * acc) * 2 ^ d := by rw [pow_succ]; ring
        rw [heq]; exact Nat.mul_le_mul_right _ (by omega)
      have h2' : (2 * acc + 1) * 2 ^ d ≤ (acc + 1) * 2 ^ (d + 1) := by
        have heq : (acc + 1) * 2 ^ (d + 1) = (2 * acc + 2) * 2 ^ d := by rw [pow_succ]; ring
        rw [heq]; exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨min_le_min_left b h1', min_le_min_left b h2'⟩
    let lo0 := min b (2 * acc * 2 ^ d)
    let hi0 := min b ((2 * acc + 1) * 2 ^ d)
    let lo1 := min b ((2 * acc + 1) * 2 ^ d)
    let hi1 := min b ((2 * acc + 1 + 1) * 2 ^ d)
    let mL := ∑ j : Fin (hi0 - lo0), m_rem ⟨lo0 + j.1, by omega⟩
    let mR := ∑ j : Fin (hi1 - lo1), m_rem ⟨lo1 + j.1, by omega⟩
    let eIdx : Fin (hi0 - lo0) ⊕ Fin (hi1 - lo1) ≃ Fin (hi - lo) :=
      finSumFinEquiv.trans (finCongr (by omega : (hi0 - lo0) + (hi1 - lo1) = hi - lo))
    let P : Fin (hi0 - lo0) ⊕ Fin (hi1 - lo1) → Fin b := fun s => ⟨lo + (eIdx s).1, by omega⟩
    have hPL : ∀ j : Fin (hi0 - lo0), (⟨lo0 + j.1, by omega⟩ : Fin b) = P (Sum.inl j) := by
      intro j; apply Fin.ext; dsimp only [P, eIdx]; simp [finSumFinEquiv_apply_left]; omega
    have hPR : ∀ j : Fin (hi1 - lo1), (⟨lo1 + j.1, by omega⟩ : Fin b) = P (Sum.inr j) := by
      intro j; apply Fin.ext; dsimp only [P, eIdx]; simp [finSumFinEquiv_apply_right]; omega
    let eSlice : Fin (mL + mR) ≃ Fin (∑ j : Fin (hi - lo), m_rem ⟨lo + j.1, by omega⟩) :=
      let s1 := finSumFinEquiv (m := mL) (n := mR) |>.symm
      let s2 := Equiv.sumCongr
        ((finSigmaFinEquiv (n := fun j : Fin (hi0 - lo0) => m_rem ⟨lo0 + j.1, by omega⟩)).symm.trans
          (Equiv.sigmaCongrRight fun j => finCongr (congrArg m_rem (hPL j))))
        ((finSigmaFinEquiv (n := fun j : Fin (hi1 - lo1) => m_rem ⟨lo1 + j.1, by omega⟩)).symm.trans
          (Equiv.sigmaCongrRight fun j => finCongr (congrArg m_rem (hPR j))))
      let s3 : ((Σ j : Fin (hi0 - lo0), Fin (m_rem (P (Sum.inl j)))) ⊕
                (Σ j : Fin (hi1 - lo1), Fin (m_rem (P (Sum.inr j))))) ≃
               (Σ s : Fin (hi0 - lo0) ⊕ Fin (hi1 - lo1), Fin (m_rem (P s))) :=
        ⟨fun x => Sum.casesOn x (fun p => ⟨Sum.inl p.1, p.2⟩) (fun q => ⟨Sum.inr q.1, q.2⟩),
         fun ⟨s, k⟩ => match s, k with
           | Sum.inl j, k => Sum.inl ⟨j, k⟩
           | Sum.inr j, k => Sum.inr ⟨j, k⟩,
         fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl,
         fun ⟨s, k⟩ => by cases s <;> rfl⟩
      let s4 := Equiv.sigmaCongr (β₂ := fun j : Fin (hi - lo) => Fin (m_rem ⟨lo + j.1, by omega⟩)) eIdx (fun _ => Equiv.refl _)
      (((s1.trans s2).trans s3).trans s4).trans
        (finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩))
    refine runSpec_congr_equiv eSlice (fun idx a _ => ?_) hrun
    by_cases hltL : idx.1 < mL
    · rw [dif_pos hltL]
      have hsym : (finSumFinEquiv (m := mL) (n := mR)).symm idx = Sum.inl ⟨idx.1, hltL⟩ := by
        apply (finSumFinEquiv (m := mL) (n := mR)).injective
        rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv_apply_left])
      let p := (finSigmaFinEquiv (n := fun j : Fin (hi0 - lo0) => m_rem ⟨lo0 + j.1, by omega⟩)).symm ⟨idx.1, hltL⟩
      have hsymE : (finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩)).symm (eSlice idx) =
          ⟨eIdx (Sum.inl p.1), (finCongr (congrArg m_rem (hPL p.1))) p.2⟩ := by
        dsimp only [eSlice, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply, hsym]; rfl
      have hfn := out_rem_sigma_eq (m_rem := m_rem) (out_rem := out_rem) (f := fun j : Fin (hi - lo) => ⟨lo + j.1, by omega⟩) hsymE
      rw [congrFun hfn a]
      exact congrFun (out_rem_cast (m_rem := m_rem) (out_rem := out_rem) (hPL p.1) p.2).symm a
    · rw [dif_neg hltL]
      have hsym : (finSumFinEquiv (m := mL) (n := mR)).symm idx =
          Sum.inr ⟨idx.1 - mL, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hltL) idx.2⟩ := by
        apply (finSumFinEquiv (m := mL) (n := mR)).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (by simp [finSumFinEquiv_apply_right, Nat.add_sub_of_le (Nat.le_of_not_lt hltL)])
      let q := (finSigmaFinEquiv (n := fun j : Fin (hi1 - lo1) => m_rem ⟨lo1 + j.1, by omega⟩)).symm
        ⟨idx.1 - mL, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hltL) idx.2⟩
      have hsymE : (finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩)).symm (eSlice idx) =
          ⟨eIdx (Sum.inr q.1), (finCongr (congrArg m_rem (hPR q.1))) q.2⟩ := by
        dsimp only [eSlice, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply, hsym]; rfl
      have hfn := out_rem_sigma_eq (m_rem := m_rem) (out_rem := out_rem) (f := fun j : Fin (hi - lo) => ⟨lo + j.1, by omega⟩) hsymE
      rw [congrFun hfn a]
      exact congrFun (out_rem_cast (m_rem := m_rem) (out_rem := out_rem) (hPR q.1) q.2).symm a

private lemma spec_fGuessRange {dst boundVar w FP memBound : ℕ} {mem₀ : ℕ → ℕ}
    (hw : 1 ≤ w) (hdst : FP + dst < memBound) (hbVar : FP + boundVar < memBound)
    (hb1 : 1 ≤ mem₀ (FP + boundVar)) (hb2 : 2 * mem₀ (FP + boundVar) < 2 ^ w)
    (hMB : memBound < 2 ^ w) (hMem₀ : ∀ i, i < memBound → mem₀ i < 2 ^ w) :
    FragSpec (fGuessRange dst boundVar) w FP memBound mem₀
      (35 * (Nat.log 2 (mem₀ (FP + boundVar) + 1) + 2)) (mem₀ (FP + boundVar))
      (fun i => Function.update mem₀ (FP + dst) i.1) := by
  let b := mem₀ (FP + boundVar)
  refine ⟨⟨hw, by omega, hMB, hMem₀, fun i a => ⟨fun ha => ?_, fun ha => ?_⟩⟩, ?_⟩
  · dsimp only
    by_cases heq : a = FP + dst
    · subst heq; rw [Function.update_self]; exact Nat.lt_trans i.2 (by omega)
    · rw [Function.update_of_ne heq]; exact hMem₀ a ha
  · dsimp only; rw [Function.update_of_ne (by omega)]
  · intro prog base hcode st₀ S_rem T_tot m_rem out_rem hh hpc hr7 hmem0 hT hcont
    have hraw := (codeAt_iff_raw prog base (fGuessRange dst boundVar)).mp hcode
    dsimp only [fGuessRange] at hraw
    have hP0 := rawCodeAt_append_left hraw
    have hLoop := rawCodeAt_append_right hraw
    have d0 := detExec_loadVar (rawCodeAt_append_left hP0) (by decide) hMB hbVar hh hpc hr7
    let st1 : RAMState w :=
      { st₀ with pc := base + 3
                 regs := Function.update (Function.update st₀.regs 6 (BitVec.ofNat w (FP + boundVar))) 1 (st₀.mem (FP + boundVar)) }
    have hSet := rawCodeAt_append_right hP0
    have hs0 := hSet 0 (by simp); have hs1 := hSet 1 (by simp)
    have hs2 := hSet 2 (by simp); have hs3 := hSet 3 (by simp)
    simp only [emitLoadVar, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hs0 hs1 hs2 hs3
    let st1a : RAMState w := { st1 with pc := base + 4, regs := Function.update st1.regs 3 (BitVec.ofNat w 1) }
    let st1b : RAMState w := { st1a with pc := base + 5, regs := Function.update st1a.regs 4 (BitVec.ofNat w 0) }
    let st1c : RAMState w := { st1b with pc := base + 6, regs := Function.update st1b.regs 0 (BitVec.ofNat w 0) }
    let stL : RAMState w := { st1c with pc := base + 7, regs := Function.update st1c.regs 2 (BitVec.ofNat w 1) }
    have d1 : DetExec prog memBound 4 st1 stL :=
      detExec_trans (detExec_trans (detExec_trans
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1) (d := 3) (val := 1) hh (by simpa [st1] using hs0)) (ramState_ext rfl rfl rfl rfl rfl))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1a) (d := 4) (val := 0) hh (by simpa [st1a] using hs1)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1b) (d := 0) (val := 0) hh (by simpa [st1b] using hs2)) (ramState_ext rfl rfl rfl rfl rfl)))
        (detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st1c) (d := 2) (val := 1) hh (by simpa [st1c] using hs3)) (ramState_ext rfl rfl rfl rfl rfl))
    have hLoop' : RawCodeAt prog (base + 7) (fGuessLoop (base + 7) dst) := by
      simpa [emitLoadVar] using hLoop
    have hcl : Nat.clog 2 b ≤ Nat.log 2 (mem₀ (FP + boundVar) + 1) + 1 := nat_clog_two_le_log_succ b
    have hrunL := cps_fGuessLoop (origMem := st₀.mem) (mem₀ := mem₀) hw hdst hMB hb1 hb2 hLoop'
      S_rem m_rem out_rem
      (fun i st₁ T' hh₁ hpc₁ hr7₁ hmem₁ hge₁ hT' =>
        hcont i st₁ T' hh₁ (by dsimp [fGuessRange]; omega) hr7₁ hmem₁ hge₁ hT')
      (Nat.clog 2 b) 0 0 (T_tot - 7) stL (Nat.zero_add _) (by simp) (by omega)
      hh rfl (by simp [stL, st1c]) (by simp [stL, st1c, st1b, st1a, st1, hmem0 _ hbVar])
      (by simp [stL]) (by simp [stL, st1c, st1b, st1a]) (by simp [stL, st1c, st1b])
      (by simp [stL, st1c, st1b, st1a, st1, hr7]) hmem0 (fun _ _ => rfl)
    have hrun := cps_prepend_det (by omega) (detExec_trans d0 d1) hrunL
    let lo := min b (0 * 2 ^ Nat.clog 2 b)
    let hi := min b ((0 + 1) * 2 ^ Nat.clog 2 b)
    have hlo : lo = 0 := by simp [lo]
    have hhi : hi = b := by
      dsimp only [hi]; simp only [Nat.zero_add, one_mul]
      exact min_eq_left (Nat.le_pow_clog (by omega : 1 < 2) b)
    have hdiff : hi - lo = b := by omega
    let eIdx : Fin (hi - lo) ≃ Fin b := finCongr hdiff
    have hP : ∀ j : Fin (hi - lo), (⟨lo + j.1, by omega⟩ : Fin b) = eIdx j := by
      intro j; apply Fin.ext; exact (congrArg (· + j.1) hlo).trans (Nat.zero_add j.1)
    let eTop : Fin (∑ j : Fin (hi - lo), m_rem ⟨lo + j.1, by omega⟩) ≃ Fin (∑ i : Fin b, m_rem i) :=
      ((finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩)).symm.trans
        ((Equiv.sigmaCongrRight fun j => finCongr (congrArg m_rem (hP j))).trans
          (Equiv.sigmaCongr (β₂ := fun i => Fin (m_rem i)) eIdx (fun _ => Equiv.refl _)))).trans
        (finSigmaFinEquiv (n := m_rem))
    refine runSpec_congr_equiv eTop (fun idx a _ => ?_) hrun
    let p := (finSigmaFinEquiv (n := fun j : Fin (hi - lo) => m_rem ⟨lo + j.1, by omega⟩)).symm idx
    have hsymE : (finSigmaFinEquiv (n := m_rem)).symm (eTop idx) =
        ⟨eIdx p.1, (finCongr (congrArg m_rem (hP p.1))) p.2⟩ := by
      dsimp only [eTop, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]; rfl
    have hfn := out_rem_sigma_eq (m_rem := m_rem) (out_rem := out_rem) (f := id) hsymE
    dsimp only [id] at hfn
    rw [congrFun hfn a]
    exact congrFun (out_rem_cast (m_rem := m_rem) (out_rem := out_rem) (hP p.1) p.2).symm a

/-- Clause (24): `fInitRun f`. -/
private def initCopySlot (j : ℕ) : List RAMInstr :=
  [.loadImm 0 j, .loadMem 1 0, .add 2 7 0, .storeMem 2 1]

private def initPrologue : List RAMInstr :=
  [.loadImm 0 2, .loadMem 1 0, .add 1 1 1, .add 1 1 1, .loadImm 2 23, .add 7 1 2] ++
  initCopySlot 0 ++ initCopySlot 1 ++ initCopySlot 2 ++ initCopySlot 3 ++
  initCopySlot 4 ++ initCopySlot 5 ++ initCopySlot 6

private def fInitRun (f : Frag) : RAMProgram :=
  initPrologue ++ f.emit 34 ++ [.haltAccept]

private lemma detExec_initCopySlot {w FP memBound base j : ℕ} {prog : RAMProgram}
    {st : RAMState w}
    (hcode : RawCodeAt prog base (initCopySlot j))
    (hj : j < 7) (hFP7 : FP + 7 ≤ memBound) (hMB : memBound < 2 ^ w)
    (hh : st.halted = false) (hpc : st.pc = base) (hr7 : st.regs 7 = BitVec.ofNat w FP) :
    DetExec prog memBound 4 st
      { st with
        pc := base + 4
        regs := Function.update (Function.update (Function.update st.regs 0 (BitVec.ofNat w j))
          1 (st.mem j)) 2 (BitVec.ofNat w (FP + j))
        mem := Function.update st.mem (FP + j) (st.mem j) } := by
  have h0 := hcode 0 (by simp [initCopySlot])
  have h1 := hcode 1 (by simp [initCopySlot])
  have h2 := hcode 2 (by simp [initCopySlot])
  have h3 := hcode 3 (by simp [initCopySlot])
  simp only [initCopySlot, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2 h3
  have hj_lt : j < 2 ^ w := by omega
  have hFPj_lt : FP + j < memBound := by omega
  have hFPj_w : FP + j < 2 ^ w := Nat.lt_trans hFPj_lt hMB
  let r1 := Function.update st.regs 0 (BitVec.ofNat w j)
  let st1 : RAMState w := { st with pc := base + 1, regs := r1 }
  have d0' : DetExec prog memBound 1 st st1 :=
    detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st) (d := 0) (val := j) hh (by rwa [hpc]))
      (ramState_ext (by dsimp [st1]; omega) rfl rfl rfl rfl)
  let r2 := Function.update r1 1 (st.mem j)
  let st2 : RAMState w := { st with pc := base + 2, regs := r2 }
  have d1' : DetExec prog memBound 1 st1 st2 :=
    detExec_eq_right (detExec_loadMem (memBound := memBound) (st := st1) (d := 1) (a := 0) hh (by simpa [st1] using h1))
      (ramState_ext rfl (by dsimp [st1, st2, r2, r1]; rw [Function.update_self, bv_toNat_ofNat_lt hj_lt]) rfl rfl rfl)
  let r3 := Function.update r2 2 (BitVec.ofNat w (FP + j))
  let st3 : RAMState w := { st with pc := base + 3, regs := r3 }
  have d2' : DetExec prog memBound 1 st2 st3 :=
    detExec_eq_right (detExec_add (memBound := memBound) (st := st2) (d := 2) (a := 7) (b := 0) hh (by simpa [st2] using h2))
      (ramState_ext rfl (by dsimp [st2, st3, r3, r2, r1]; simp [hr7, bv_add_ofNat]) rfl rfl rfl)
  have haddr : (st3.regs 2).toNat = FP + j := by
    dsimp only [st3, r3]; rw [Function.update_self, bv_toNat_ofNat_lt hFPj_w]
  have d3 := detExec_storeMem (memBound := memBound) (st := st3) (a := 2) (s := 1) hh (by simpa [st3] using h3)
    (by rwa [haddr])
  exact detExec_eq_right (detExec_trans (detExec_trans (detExec_trans d0' d1') d2') d3)
    (ramState_ext rfl rfl (by dsimp [st3, r3, r2, r1]; rw [haddr]; simp) rfl rfl)

private lemma spec_fInitRun {f : Frag} {w memBound T S m : ℕ}
    {D_in : ℕ → BitVec w} {outMem : Fin m → (ℕ → ℕ)}
    (_hw : 1 ≤ w)
    (hFP7 : (7 + 4 * (D_in 2).toNat + 16) + 7 ≤ memBound)
    (hMB : memBound < 2 ^ w) (hT : S + 80 ≤ T)
    (hSpec : FragSpec f w (7 + 4 * (D_in 2).toNat + 16) memBound
      (fun a =>
        let FP := 7 + 4 * (D_in 2).toNat + 16
        if a = FP + 0 then (D_in 0).toNat
        else if a = FP + 1 then (D_in 1).toNat
        else if a = FP + 2 then (D_in 2).toNat
        else if a = FP + 3 then (D_in 3).toNat
        else if a = FP + 4 then (D_in 4).toNat
        else if a = FP + 5 then (D_in 5).toNat
        else if a = FP + 6 then (D_in 6).toNat
        else (D_in a).toNat) S m outMem) :
    (∀ coins : Fin T → Bool,
      (ramRun (fInitRun f) D_in T coins).1.halted = true ∧
      ∀ a : ℕ, memBound ≤ a →
        (ramRun (fInitRun f) D_in T coins).1.mem a = D_in a) ∧
    ∃ eAcc : { coins : Fin T → Bool // ramAccepts (fInitRun f) T D_in coins = true } ≃ Fin m,
      ∀ (acc : { coins : Fin T → Bool // ramAccepts (fInitRun f) T D_in coins = true })
        (a : ℕ), a < memBound →
        (ramRun (fInitRun f) D_in T acc.1).1.mem a = BitVec.ofNat w (outMem (eAcc acc) a) := by
  let FP : ℕ := 7 + 4 * (D_in 2).toNat + 16
  let prog := fInitRun f
  have hraw : RawCodeAt prog 0 (initPrologue ++ f.emit 34 ++ [.haltAccept]) :=
    rawCodeAt_self (initPrologue ++ f.emit 34 ++ [.haltAccept])
  have hP0 := rawCodeAt_append_left hraw
  have hHalt := rawCodeAt_append_right hraw
  have hInit := rawCodeAt_append_left hP0
  have hBodyRaw := rawCodeAt_append_right hP0
  have hInitLen : initPrologue.length = 34 := by decide
  have hcode_f : CodeAt prog 34 f :=
    (codeAt_iff_raw prog 34 f).mpr (by simpa [hInitLen] using hBodyRaw)
  have hHaltAt : prog[34 + f.len]? = some .haltAccept := by
    have h0 := hHalt 0 (by simp)
    simp only [List.length_append, hInitLen, f.len_eq, List.getElem_cons_zero, Nat.zero_add,
      Nat.add_zero] at h0
    exact h0
  -- Split `initPrologue` into setup (6 instrs) + 7 copy slots
  dsimp only [initPrologue] at hInit
  have hc6 := rawCodeAt_append_right hInit
  have hp5 := rawCodeAt_append_left hInit
  have hc5 := rawCodeAt_append_right hp5
  have hp4 := rawCodeAt_append_left hp5
  have hc4 := rawCodeAt_append_right hp4
  have hp3 := rawCodeAt_append_left hp4
  have hc3 := rawCodeAt_append_right hp3
  have hp2 := rawCodeAt_append_left hp3
  have hc2 := rawCodeAt_append_right hp2
  have hp1 := rawCodeAt_append_left hp2
  have hc1 := rawCodeAt_append_right hp1
  have hp0 := rawCodeAt_append_left hp1
  have hc0 := rawCodeAt_append_right hp0
  have hSetup := rawCodeAt_append_left hp0
  -- Execute setup (6 steps) from `RAMState.init w D_in`
  let st₀ := RAMState.init w D_in
  have hs0 := hSetup 0 (by simp); have hs1 := hSetup 1 (by simp); have hs2 := hSetup 2 (by simp)
  have hs3 := hSetup 3 (by simp); have hs4 := hSetup 4 (by simp); have hs5 := hSetup 5 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add] at hs0 hs1 hs2 hs3 hs4 hs5
  have h2lt : 2 < 2 ^ w := by omega
  let r1 := Function.update st₀.regs 0 (BitVec.ofNat w 2)
  let st1 : RAMState w := { st₀ with pc := 1, regs := r1 }
  have d0' : DetExec prog memBound 1 st₀ st1 :=
    detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st₀) (d := 0) (val := 2) rfl (by simpa [st₀, RAMState.init] using hs0))
      (ramState_ext rfl rfl rfl rfl rfl)
  let r2 := Function.update r1 1 (D_in 2)
  let st2 : RAMState w := { st₀ with pc := 2, regs := r2 }
  have d1' : DetExec prog memBound 1 st1 st2 :=
    detExec_eq_right (detExec_loadMem (memBound := memBound) (st := st1) (d := 1) (a := 0) rfl (by simpa [st1] using hs1))
      (ramState_ext rfl (by dsimp [st1, st2, r2, r1, st₀, RAMState.init]; rw [Function.update_self, bv_toNat_ofNat_lt h2lt]) rfl rfl rfl)
  let r3 := Function.update r2 1 (BitVec.ofNat w (2 * (D_in 2).toNat))
  let st3 : RAMState w := { st₀ with pc := 3, regs := r3 }
  have d2' : DetExec prog memBound 1 st2 st3 :=
    detExec_eq_right (detExec_add (memBound := memBound) (st := st2) (d := 1) (a := 1) (b := 1) rfl (by simpa [st2] using hs2))
      (ramState_ext rfl (by
        dsimp [st2, st3, r3, r2]
        rw [Function.update_self]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, two_mul]) rfl rfl rfl)
  let r4 := Function.update r3 1 (BitVec.ofNat w (4 * (D_in 2).toNat))
  let st4 : RAMState w := { st₀ with pc := 4, regs := r4 }
  have d3' : DetExec prog memBound 1 st3 st4 :=
    detExec_eq_right (detExec_add (memBound := memBound) (st := st3) (d := 1) (a := 1) (b := 1) rfl (by simpa [st3] using hs3))
      (ramState_ext rfl (by
        dsimp [st3, st4, r4, r3]
        rw [Function.update_self, bv_add_ofNat, show 2 * (D_in 2).toNat + 2 * (D_in 2).toNat = 4 * (D_in 2).toNat by omega]) rfl rfl rfl)
  let r5 := Function.update r4 2 (BitVec.ofNat w 23)
  let st5 : RAMState w := { st₀ with pc := 5, regs := r5 }
  have d4' : DetExec prog memBound 1 st4 st5 :=
    detExec_eq_right (detExec_loadImm (memBound := memBound) (st := st4) (d := 2) (val := 23) rfl (by simpa [st4] using hs4))
      (ramState_ext rfl rfl rfl rfl rfl)
  let r6 := Function.update r5 7 (BitVec.ofNat w FP)
  let st6 : RAMState w := { st₀ with pc := 6, regs := r6 }
  have d5' : DetExec prog memBound 1 st5 st6 :=
    detExec_eq_right (detExec_add (memBound := memBound) (st := st5) (d := 7) (a := 1) (b := 2) rfl (by simpa [st5] using hs5))
      (ramState_ext rfl (by
        dsimp [st5, st6, r6, r5, r4]
        simp only [Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2), Function.update_self, bv_add_ofNat]
        congr 2; dsimp [FP]; omega) rfl rfl rfl)
  have dSetup := detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans d0' d1') d2') d3') d4') d5'
  -- Execute 7 copy slots (28 steps)
  have dc0 := detExec_initCopySlot (FP := FP) (st := st6) (by simpa using hc0) (by omega) hFP7 hMB rfl rfl (by simp [st6, r6])
  let stC0 := { st6 with pc := 10
                         regs := Function.update (Function.update (Function.update st6.regs 0 (BitVec.ofNat w 0)) 1 (st6.mem 0)) 2 (BitVec.ofNat w (FP + 0))
                         mem := Function.update st6.mem (FP + 0) (st6.mem 0) }
  have dc1 := detExec_initCopySlot (FP := FP) (st := stC0) (by simpa [initCopySlot] using hc1) (by omega) hFP7 hMB rfl rfl (by simp [stC0, st6, r6])
  let stC1 := { stC0 with pc := 14
                          regs := Function.update (Function.update (Function.update stC0.regs 0 (BitVec.ofNat w 1)) 1 (stC0.mem 1)) 2 (BitVec.ofNat w (FP + 1))
                          mem := Function.update stC0.mem (FP + 1) (stC0.mem 1) }
  have dc2 := detExec_initCopySlot (FP := FP) (st := stC1) (by simpa [initCopySlot] using hc2) (by omega) hFP7 hMB rfl rfl (by simp [stC1, stC0, st6, r6])
  let stC2 := { stC1 with pc := 18
                          regs := Function.update (Function.update (Function.update stC1.regs 0 (BitVec.ofNat w 2)) 1 (stC1.mem 2)) 2 (BitVec.ofNat w (FP + 2))
                          mem := Function.update stC1.mem (FP + 2) (stC1.mem 2) }
  have dc3 := detExec_initCopySlot (FP := FP) (st := stC2) (by simpa [initCopySlot] using hc3) (by omega) hFP7 hMB rfl rfl (by simp [stC2, stC1, stC0, st6, r6])
  let stC3 := { stC2 with pc := 22
                          regs := Function.update (Function.update (Function.update stC2.regs 0 (BitVec.ofNat w 3)) 1 (stC2.mem 3)) 2 (BitVec.ofNat w (FP + 3))
                          mem := Function.update stC2.mem (FP + 3) (stC2.mem 3) }
  have dc4 := detExec_initCopySlot (FP := FP) (st := stC3) (by simpa [initCopySlot] using hc4) (by omega) hFP7 hMB rfl rfl (by simp [stC3, stC2, stC1, stC0, st6, r6])
  let stC4 := { stC3 with pc := 26
                          regs := Function.update (Function.update (Function.update stC3.regs 0 (BitVec.ofNat w 4)) 1 (stC3.mem 4)) 2 (BitVec.ofNat w (FP + 4))
                          mem := Function.update stC3.mem (FP + 4) (stC3.mem 4) }
  have dc5 := detExec_initCopySlot (FP := FP) (st := stC4) (by simpa [initCopySlot] using hc5) (by omega) hFP7 hMB rfl rfl (by simp [stC4, stC3, stC2, stC1, stC0, st6, r6])
  let stC5 := { stC4 with pc := 30
                          regs := Function.update (Function.update (Function.update stC4.regs 0 (BitVec.ofNat w 5)) 1 (stC4.mem 5)) 2 (BitVec.ofNat w (FP + 5))
                          mem := Function.update stC4.mem (FP + 5) (stC4.mem 5) }
  have dc6 := detExec_initCopySlot (FP := FP) (st := stC5) (by simpa [initCopySlot] using hc6) (by omega) hFP7 hMB rfl rfl (by simp [stC5, stC4, stC3, stC2, stC1, stC0, st6, r6])
  let st34 := { stC5 with pc := 34
                          regs := Function.update (Function.update (Function.update stC5.regs 0 (BitVec.ofNat w 6)) 1 (stC5.mem 6)) 2 (BitVec.ofNat w (FP + 6))
                          mem := Function.update stC5.mem (FP + 6) (stC5.mem 6) }
  have dProl : DetExec prog memBound 34 st₀ st34 :=
    detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans (detExec_trans dSetup dc0) dc1) dc2) dc3) dc4) dc5) dc6
  have hmem34 : ∀ a, a < memBound →
      st34.mem a = BitVec.ofNat w (
        if a = FP + 0 then (D_in 0).toNat
        else if a = FP + 1 then (D_in 1).toNat
        else if a = FP + 2 then (D_in 2).toNat
        else if a = FP + 3 then (D_in 3).toNat
        else if a = FP + 4 then (D_in 4).toNat
        else if a = FP + 5 then (D_in 5).toNat
        else if a = FP + 6 then (D_in 6).toNat
        else (D_in a).toNat) := by
    intro a _
    have hFP23 : 23 ≤ FP := by dsimp [FP]; omega
    have hD6 : stC5.mem 6 = D_in 6 := by simp [stC5, stC4, stC3, stC2, stC1, stC0, st6, st₀, RAMState.init, show 6 ≠ FP + 5 by omega, show 6 ≠ FP + 4 by omega, show 6 ≠ FP + 3 by omega, show 6 ≠ FP + 2 by omega, show 6 ≠ FP + 1 by omega, show 6 ≠ FP by omega]
    have hD5 : stC4.mem 5 = D_in 5 := by simp [stC4, stC3, stC2, stC1, stC0, st6, st₀, RAMState.init, show 5 ≠ FP + 4 by omega, show 5 ≠ FP + 3 by omega, show 5 ≠ FP + 2 by omega, show 5 ≠ FP + 1 by omega, show 5 ≠ FP by omega]
    have hD4 : stC3.mem 4 = D_in 4 := by simp [stC3, stC2, stC1, stC0, st6, st₀, RAMState.init, show 4 ≠ FP + 3 by omega, show 4 ≠ FP + 2 by omega, show 4 ≠ FP + 1 by omega, show 4 ≠ FP by omega]
    have hD3 : stC2.mem 3 = D_in 3 := by simp [stC2, stC1, stC0, st6, st₀, RAMState.init, show 3 ≠ FP + 2 by omega, show 3 ≠ FP + 1 by omega, show 3 ≠ FP by omega]
    have hD2 : stC1.mem 2 = D_in 2 := by simp [stC1, stC0, st6, st₀, RAMState.init, show 2 ≠ FP + 1 by omega, show 2 ≠ FP by omega]
    have hD1 : stC0.mem 1 = D_in 1 := by simp [stC0, st6, st₀, RAMState.init, show 1 ≠ FP by omega]
    have hD0 : st6.mem 0 = D_in 0 := rfl
    by_cases h0 : a = FP + 0
    · subst h0; rw [if_pos rfl]
      simp [st34, stC5, stC4, stC3, stC2, stC1, stC0, hD0, BitVec.ofNat_toNat]
    · rw [if_neg h0]
      by_cases h1 : a = FP + 1
      · subst h1; rw [if_pos rfl]
        simp [st34, stC5, stC4, stC3, stC2, stC1, hD1, BitVec.ofNat_toNat]
      · rw [if_neg h1]
        by_cases h2 : a = FP + 2
        · subst h2; rw [if_pos rfl]
          simp [st34, stC5, stC4, stC3, stC2, hD2, BitVec.ofNat_toNat]
        · rw [if_neg h2]
          by_cases h3 : a = FP + 3
          · subst h3; rw [if_pos rfl]
            simp [st34, stC5, stC4, stC3, hD3, BitVec.ofNat_toNat]
          · rw [if_neg h3]
            by_cases h4 : a = FP + 4
            · subst h4; rw [if_pos rfl]
              simp [st34, stC5, stC4, hD4, BitVec.ofNat_toNat]
            · rw [if_neg h4]
              by_cases h5 : a = FP + 5
              · subst h5; rw [if_pos rfl]
                simp [st34, stC5, hD5, BitVec.ofNat_toNat]
              · rw [if_neg h5]
                by_cases h6 : a = FP + 6
                · subst h6; rw [if_pos rfl]
                  simp [st34, hD6, BitVec.ofNat_toNat]
                · rw [if_neg h6]
                  have h0' : a ≠ FP := by simpa using h0
                  simp [st34, stC5, stC4, stC3, stC2, stC1, stC0, st6, st₀, RAMState.init,
                    h0', h1, h2, h3, h4, h5, h6, BitVec.ofNat_toNat]
  have hge34 : ∀ a, memBound ≤ a → st34.mem a = D_in a := detExec_mem_ge dProl
  have hrun34 := hSpec.2 prog 34 hcode_f st34 1 (T - 34) (fun _ => 1) (fun i _ => outMem i)
    rfl rfl (by simp [st34, stC5, stC4, stC3, stC2, stC1, stC0, st6, r6, FP]) hmem34 (by omega)
    (fun i st₁ T' hh₁ hpc₁ _hr7₁ hmem₁ hge₁ hT' =>
      cps_haltAccept hT' hh₁ (by rwa [hpc₁]) hmem₁ hge₁)
  have hrun0 := cps_prepend_det (by omega) dProl (runSpec_congr_origMem hge34 hrun34)
  let eSum1 : Fin (∑ _i : Fin m, (1 : ℕ)) ≃ Fin m :=
    (finSigmaFinEquiv (n := fun _ : Fin m => (1 : ℕ))).symm.trans
      ⟨fun p => p.1, fun i => ⟨i, 0⟩, fun ⟨i, j⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subsingleton.elim (0 : Fin 1) j)), fun _ => rfl⟩
  have hrunFin := runSpec_congr_equiv eSum1 (fun idx a _ => by
    dsimp only [eSum1, Equiv.trans_apply]; rfl) hrun0
  rcases hrunFin with ⟨hhalt, eAcc0, hmemAcc⟩
  constructor
  · intro coins
    rw [ramRunFrom_init]
    exact hhalt coins
  · have haccEq : ∀ c, ramAccepts prog T D_in c = ramAcceptFrom prog T st₀ c := fun c => by
      simp [ramAccepts, ramAcceptFrom, ramRunFrom_init, st₀]
    let eSub : { c : Fin T → Bool // ramAccepts prog T D_in c = true } ≃
        { c : Fin T → Bool // ramAcceptFrom prog T st₀ c = true } :=
      Equiv.subtypeEquivRight (fun c => by rw [haccEq c])
    refine ⟨eSub.trans eAcc0, fun acc a ha => ?_⟩
    rw [ramRunFrom_init]
    exact hmemAcc (eSub acc) a ha

end HalvingRAMCompiler
end SimpleOmega94

/-! ## Section 7: Top-Level `theorem solution` Matching `SimpleOmega94.halving_ram_compiler` -/

open SimpleOmega94 in
open SimpleOmega94.HalvingRAMCompiler in
theorem solution :
    ∃ (Frag : Type)
      (fInitRun : Frag → RAMProgram)
      (fSkip : Frag)
      (fSeq : Frag → Frag → Frag)
      (fSet : ℕ → ℕ → Frag)
      (fCopy : ℕ → ℕ → Frag)
      (fLoad : ℕ → ℕ → Frag)
      (fStore : ℕ → ℕ → Frag)
      (fStoreAbs0 : ℕ → Frag)
      (fAdd : ℕ → ℕ → ℕ → Frag)
      (fSub : ℕ → ℕ → ℕ → Frag)
      (fXor : ℕ → ℕ → ℕ → Frag)
      (fShl : ℕ → ℕ → ℕ → Frag)
      (fShr : ℕ → ℕ → ℕ → Frag)
      (fMul : ℕ → ℕ → ℕ → Frag)
      (fDivMod : ℕ → ℕ → ℕ → ℕ → Frag)
      (fAnd : ℕ → ℕ → ℕ → Frag)
      (fTestBit : ℕ → ℕ → ℕ → Frag)
      (fLog2 : ℕ → ℕ → Frag)
      (fClog2 : ℕ → ℕ → Frag)
      (fIfLt : ℕ → ℕ → Frag → Frag → Frag)
      (fWhileLt : ℕ → ℕ → Frag → Frag)
      (fGuessRange : ℕ → ℕ → Frag)
      (FragSpec : Frag → ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → (m : ℕ) → (Fin m → (ℕ → ℕ)) → Prop),
      -- (1) Monotonicity in step budget and branch re-indexing
      (∀ f w FP memBound mem₀ S S' m m' outMem (e : Fin m' ≃ Fin m),
        S ≤ S' →
        FragSpec f w FP memBound mem₀ S m outMem →
        FragSpec f w FP memBound mem₀ S' m' (fun i => outMem (e i))) ∧
      -- (2) Output memory invariant (`< 2^w` and untouched `≥ memBound`)
      (∀ f w FP memBound mem₀ S m outMem,
        FragSpec f w FP memBound mem₀ S m outMem →
        ∀ i a, (a < memBound → outMem i a < 2 ^ w) ∧ (memBound ≤ a → outMem i a = mem₀ a)) ∧
      -- (3) `fSkip`
      (∀ w FP memBound mem₀,
        1 ≤ w → FP ≤ memBound → memBound < 2 ^ w → (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec fSkip w FP memBound mem₀ 0 1 (fun _ => mem₀)) ∧
      -- (4) `fSeq` (dependent branching composition via `finSigmaFinEquiv`)
      (∀ f₁ f₂ w FP memBound mem₀ S₁ S₂ (m₁ : ℕ) out₁ (m₂ : Fin m₁ → ℕ)
          (out₂ : ∀ i : Fin m₁, Fin (m₂ i) → (ℕ → ℕ)),
        FragSpec f₁ w FP memBound mem₀ S₁ m₁ out₁ →
        (∀ i : Fin m₁, FragSpec f₂ w FP memBound (out₁ i) S₂ (m₂ i) (out₂ i)) →
        FragSpec (fSeq f₁ f₂) w FP memBound mem₀ (S₁ + S₂) (∑ i : Fin m₁, m₂ i)
          (fun idx =>
            let p := (finSigmaFinEquiv (n := m₂)).symm idx
            out₂ p.1 p.2)) ∧
      -- (5) `fSet dst val`
      (∀ dst val w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → memBound < 2 ^ w → (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fSet dst val) w FP memBound mem₀ 10 1
          (fun _ => Function.update mem₀ (FP + dst) (val % 2 ^ w))) ∧
      -- (6) `fCopy dst src`
      (∀ dst src w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + src < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fCopy dst src) w FP memBound mem₀ 10 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + src)))) ∧
      -- (7) `fLoad dst addrVar`
      (∀ dst addrVar w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + addrVar < memBound →
        mem₀ (FP + addrVar) < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fLoad dst addrVar) w FP memBound mem₀ 12 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (mem₀ (FP + addrVar))))) ∧
      -- (8) `fStore addrVar srcVar`
      (∀ addrVar srcVar w FP memBound mem₀,
        1 ≤ w → FP + addrVar < memBound → FP + srcVar < memBound →
        mem₀ (FP + addrVar) < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fStore addrVar srcVar) w FP memBound mem₀ 12 1
          (fun _ => Function.update mem₀ (mem₀ (FP + addrVar)) (mem₀ (FP + srcVar)))) ∧
      -- (9) `fStoreAbs0 srcVar`
      (∀ srcVar w FP memBound mem₀,
        1 ≤ w → 0 < memBound → FP + srcVar < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fStoreAbs0 srcVar) w FP memBound mem₀ 10 1
          (fun _ => Function.update mem₀ 0 (mem₀ (FP + srcVar)))) ∧
      -- (10) `fAdd dst a b` (exact mod `2^w`)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fAdd dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) + mem₀ (FP + b)) % 2 ^ w))) ∧
      -- (11) `fSub dst a b` (exact when `mem[FP+b] ≤ mem[FP+a]`)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        mem₀ (FP + b) ≤ mem₀ (FP + a) →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fSub dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) - mem₀ (FP + b)))) ∧
      -- (12) `fXor dst a b`
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fXor dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) ^^^ mem₀ (FP + b)))) ∧
      -- (13) `fShl dst a b` (exact mod `2^w`)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fShl dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) <<< mem₀ (FP + b)) % 2 ^ w))) ∧
      -- (14) `fShr dst a b`
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fShr dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) >>> mem₀ (FP + b)))) ∧
      -- (15) `fMul dst a b` (exact mod `2^w` in `O(log(a+1)+1)` steps, independent of `w`!)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fMul dst a b) w FP memBound mem₀ (30 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) * mem₀ (FP + b)) % 2 ^ w))) ∧
      -- (16) `fDivMod dstQ dstR a b` (in `O(log(a+1)+1)` steps, independent of `w`!)
      (∀ dstQ dstR a b w FP memBound mem₀,
        1 ≤ w → dstQ ≠ dstR →
        FP + dstQ < memBound → FP + dstR < memBound →
        FP + a < memBound → FP + b < memBound →
        1 ≤ mem₀ (FP + b) → 2 * (mem₀ (FP + a) + 1) < 2 ^ w →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fDivMod dstQ dstR a b) w FP memBound mem₀
          (40 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update
            (Function.update mem₀ (FP + dstQ) (mem₀ (FP + a) / mem₀ (FP + b)))
            (FP + dstR) (mem₀ (FP + a) % mem₀ (FP + b)))) ∧
      -- (17) `fAnd dst a b` (bitwise AND in `O(log(a+1)+1)` steps, independent of `w`!)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fAnd dst a b) w FP memBound mem₀ (35 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) &&& mem₀ (FP + b)))) ∧
      -- (18) `fTestBit dst a k`
      (∀ dst a k w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + k < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fTestBit dst a k) w FP memBound mem₀ 20 1
          (fun _ => Function.update mem₀ (FP + dst)
            (if Nat.testBit (mem₀ (FP + a)) (mem₀ (FP + k)) then 1 else 0))) ∧
      -- (19) `fLog2 dst a`
      (∀ dst a w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fLog2 dst a) w FP memBound mem₀ (25 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) (Nat.log 2 (mem₀ (FP + a))))) ∧
      -- (20) `fClog2 dst a`
      (∀ dst a w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound →
        2 * (mem₀ (FP + a) + 1) < 2 ^ w →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fClog2 dst a) w FP memBound mem₀ (25 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) (Nat.clog 2 (mem₀ (FP + a))))) ∧
      -- (21) `fIfLt a b f₁ f₂`
      (∀ a b f₁ f₂ w FP memBound mem₀ S₁ S₂ m₁ m₂ out₁ out₂,
        1 ≤ w → FP + a < memBound → FP + b < memBound → memBound < 2 ^ w →
        (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        (mem₀ (FP + a) < mem₀ (FP + b) → FragSpec f₁ w FP memBound mem₀ S₁ m₁ out₁) →
        (¬(mem₀ (FP + a) < mem₀ (FP + b)) → FragSpec f₂ w FP memBound mem₀ S₂ m₂ out₂) →
        if _h : mem₀ (FP + a) < mem₀ (FP + b) then
          FragSpec (fIfLt a b f₁ f₂) w FP memBound mem₀ (S₁ + 15) m₁ out₁
        else
          FragSpec (fIfLt a b f₁ f₂) w FP memBound mem₀ (S₂ + 15) m₂ out₂) ∧
      -- (22) `fWhileLt a b body` (exit rule + step rule supporting data-dependent branching!)
      (∀ a b body w FP memBound mem₀,
        1 ≤ w → FP + a < memBound → FP + b < memBound → memBound < 2 ^ w →
        (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        ¬(mem₀ (FP + a) < mem₀ (FP + b)) →
        FragSpec (fWhileLt a b body) w FP memBound mem₀ 15 1 (fun _ => mem₀)) ∧
      (∀ a b body w FP memBound mem₀ S₁ S₂ (m₁ : ℕ) out₁ (m₂ : Fin m₁ → ℕ)
          (out₂ : ∀ i : Fin m₁, Fin (m₂ i) → (ℕ → ℕ)),
        1 ≤ w → FP + a < memBound → FP + b < memBound → memBound < 2 ^ w →
        (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        mem₀ (FP + a) < mem₀ (FP + b) →
        FragSpec body w FP memBound mem₀ S₁ m₁ out₁ →
        (∀ i : Fin m₁, FragSpec (fWhileLt a b body) w FP memBound (out₁ i) S₂ (m₂ i) (out₂ i)) →
        FragSpec (fWhileLt a b body) w FP memBound mem₀ (15 + S₁ + S₂) (∑ i : Fin m₁, m₂ i)
          (fun idx =>
            let p := (finSigmaFinEquiv (n := m₂)).symm idx
            out₂ p.1 p.2)) ∧
      -- (23) `fGuessRange dst boundVar` (canonical bijection with `Fin b` via `guessBit` + `haltReject`)
      (∀ dst boundVar w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + boundVar < memBound →
        1 ≤ mem₀ (FP + boundVar) → 2 * mem₀ (FP + boundVar) < 2 ^ w →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fGuessRange dst boundVar) w FP memBound mem₀
          (35 * (Nat.log 2 (mem₀ (FP + boundVar) + 1) + 2)) (mem₀ (FP + boundVar))
          (fun i => Function.update mem₀ (FP + dst) i.1)) ∧
      -- (24) Top-level execution `fInitRun`: frame init + body + `haltAccept`
      (∀ (f : Frag) (w memBound T S m : ℕ) (D_in : ℕ → BitVec w) (outMem : Fin m → (ℕ → ℕ)),
        1 ≤ w →
        let FP : ℕ := 7 + 4 * (D_in 2).toNat + 16
        let memInit : ℕ → ℕ := fun a =>
          if a = FP + 0 then (D_in 0).toNat
          else if a = FP + 1 then (D_in 1).toNat
          else if a = FP + 2 then (D_in 2).toNat
          else if a = FP + 3 then (D_in 3).toNat
          else if a = FP + 4 then (D_in 4).toNat
          else if a = FP + 5 then (D_in 5).toNat
          else if a = FP + 6 then (D_in 6).toNat
          else (D_in a).toNat
        FP + 7 ≤ memBound → memBound < 2 ^ w → S + 80 ≤ T →
        FragSpec f w FP memBound memInit S m outMem →
        (∀ coins : Fin T → Bool,
          (ramRun (fInitRun f) D_in T coins).1.halted = true ∧
          ∀ a : ℕ, memBound ≤ a →
            (ramRun (fInitRun f) D_in T coins).1.mem a = D_in a) ∧
        ∃ eAcc : { coins : Fin T → Bool // ramAccepts (fInitRun f) T D_in coins = true } ≃ Fin m,
          ∀ (acc : { coins : Fin T → Bool // ramAccepts (fInitRun f) T D_in coins = true })
            (a : ℕ), a < memBound →
            (ramRun (fInitRun f) D_in T acc.1).1.mem a = BitVec.ofNat w (outMem (eAcc acc) a)) := by
  refine ⟨Frag, fInitRun, fSkip, fSeq, fSet, fCopy, fLoad, fStore, fStoreAbs0,
    fAdd, fSub, fXor, fShl, fShr, fMul, fDivMod, fAnd, fTestBit, fLog2, fClog2,
    fIfLt, fWhileLt, fGuessRange, FragSpec,
    fun _ _ _ _ _ _ _ _ _ _ e hS h => spec_mono_reindex e hS h,
    fun _ _ _ _ _ _ _ _ h => spec_mem_inv h,
    fun _ _ _ _ hw hFP hMB hMem₀ => spec_fSkip hw hFP hMB hMem₀,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => spec_fSeq h₁ h₂,
    fun _ _ _ _ _ _ hw hdst hMB hMem₀ => spec_fSet hw hdst hMB hMem₀,
    fun _ _ _ _ _ _ hw hdst hsrc hMB hMem₀ => spec_fCopy hw hdst hsrc hMB hMem₀,
    fun _ _ _ _ _ _ hw hdst haddr hlt hMB hMem₀ => spec_fLoad hw hdst haddr hlt hMB hMem₀,
    fun _ _ _ _ _ _ hw haddr hsrc hlt hMB hMem₀ => spec_fStore hw haddr hsrc hlt hMB hMem₀,
    fun _ _ _ _ _ hw h0 hsrc hMB hMem₀ => spec_fStoreAbs0 hw h0 hsrc hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hMB hMem₀ => spec_fAdd hw hdst ha hb hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hle hMB hMem₀ => spec_fSub hw hdst ha hb hle hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hMB hMem₀ => spec_fXor hw hdst ha hb hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hMB hMem₀ => spec_fShl hw hdst ha hb hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hMB hMem₀ => spec_fShr hw hdst ha hb hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hMB hMem₀ => spec_fMul hw hdst ha hb hMB hMem₀,
    fun _ _ _ _ _ _ _ _ hw hdst hdQ hdR ha hb hb1 ha2 hMB hMem₀ =>
      spec_fDivMod hw hdst hdQ hdR ha hb hb1 ha2 hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hb hMB hMem₀ => spec_fAnd hw hdst ha hb hMB hMem₀,
    fun _ _ _ _ _ _ _ hw hdst ha hk hMB hMem₀ => spec_fTestBit hw hdst ha hk hMB hMem₀,
    fun _ _ _ _ _ _ hw hdst ha hMB hMem₀ => spec_fLog2 hw hdst ha hMB hMem₀,
    fun _ _ _ _ _ _ hw hdst ha ha2 hMB hMem₀ => spec_fClog2 hw hdst ha ha2 hMB hMem₀,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ha hb hMB hMem₀ hf₁ hf₂ =>
      spec_fIfLt hw ha hb hMB hMem₀ hf₁ hf₂,
    fun _ _ _ _ _ _ _ hw ha hb hMB hMem₀ hnt => spec_fWhileLt_exit hw ha hb hMB hMem₀ hnt,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hw ha hb hMB hMem₀ hlt hBody hRec =>
      spec_fWhileLt_step hw ha hb hMB hMem₀ hlt hBody hRec,
    fun _ _ _ _ _ _ hw hdst hbVar hb1 hb2 hMB hMem₀ =>
      spec_fGuessRange hw hdst hbVar hb1 hb2 hMB hMem₀,
    fun _ _ _ _ _ _ _ _ hw hFP7 hMB hT hSpec => spec_fInitRun hw hFP7 hMB hT hSpec⟩
