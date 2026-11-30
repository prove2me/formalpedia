-- Prove2me | Definitions.hex_61.hex_c1.Def_CountingLLL_DetCount_CL_CompA
-- name    : CountingLLL_DetCount_CL_CompA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:05:47.622051+00:00
-- url     : https://prove2.me/theorems/61c1777c-62a0-501f-81ff-2887349b4558
-- title:
--   Counting LLL II, Theorem 1.2 program verification: CompA
-- statement:
--   Library unit `CompA` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
def T1 : ℕ := 48
def T2 : ℕ := 49
def SPA : ℕ := 50
def RNA : ℕ := 51
def RNN : ℕ := 52
def RID : ℕ := 53
theorem NL_eq : NL = 48 := rfl
theorem NR_eq : NR = 4 := rfl
theorem NA_eq : NA = 16 := rfl
def addrS (k : ℕ) : ℤ := -(16 * (k : ℤ)) - 1
def addrA (j i : ℕ) : ℤ := -(16 * (i : ℤ) + j) - 1
def pushCode : ℕ → List Instr
  | 0 => []
  | n + 1 => pushCode n ++ [.store SPA n, .add SPA SPA RNN]
def popDown : ℕ → List Instr
  | 0 => []
  | n + 1 => [.add SPA SPA RNA, .load (NR + n) SPA] ++ popDown n
def dispCode : ℕ → List Instr
  | 0 => []
  | n + 1 => dispCode n ++ [.lit T1 ((n : ℤ) + 1), .jlt RID T1 n]
def epiCode : List Instr :=
  [.add SPA SPA RNA, .load RID SPA] ++ popDown (NL - NR) ++ [.lit T1 (16 * NR), .add SPA SPA T1]
def len : Stmt → ℕ
  | .skip => 0
  | .lit _ _ => 1
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .rload _ _ => 1
  | .rstore _ _ => 1
  | .aload _ _ _ => 4
  | .astore _ _ _ => 4
  | .query _ _ _ => 1
  | .seq S T => len S + len T
  | .ite _ _ S T => len S + len T + 3
  | .loop _ _ S => len S + 3
  | .call _ => 2 * NL + 4
def comp (ps : ℕ → ℕ) : Stmt → ℕ → List Instr
  | .skip, _ => []
  | .lit d z, _ => [.lit d z]
  | .add d a b, _ => [.add d a b]
  | .sub d a b, _ => [.sub d a b]
  | .mul d a b, _ => [.mul d a b]
  | .rload d a, _ => [.load d a]
  | .rstore a b, _ => [.store a b]
  | .aload d j a, _ => [.mul T1 RNN a, .lit T2 (-((j : ℤ) + 1)), .add T1 T1 T2, .load d T1]
  | .astore j a b, _ => [.mul T1 RNN a, .lit T2 (-((j : ℤ) + 1)), .add T1 T1 T2, .store T1 b]
  | .query d c b, _ => [.query d c b]
  | .seq S T, off => comp ps S off ++ comp ps T (off + len S)
  | .ite a b S T, off =>
      [.jlt a b (off + 2), .jmp (off + 3 + len S)] ++ comp ps S (off + 2) ++
        [.jmp (off + 3 + len S + len T)] ++ comp ps T (off + 3 + len S)
  | .loop a b S, off =>
      [.jlt a b (off + 2), .jmp (off + 3 + len S)] ++ comp ps S (off + 2) ++ [.jmp off]
  | .call f, off =>
      pushCode NL ++ [.lit T1 ((off + (2 * NL + 4) : ℕ) : ℤ), .store SPA T1, .add SPA SPA RNN,
        .jmp (ps f)]
theorem pushCode_length (n : ℕ) : (pushCode n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pushCode, ih] <;> omega
theorem popDown_length (n : ℕ) : (popDown n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [popDown, ih] <;> omega
theorem dispCode_length (n : ℕ) : (dispCode n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dispCode, ih] <;> omega
theorem epiCode_length : epiCode.length = 92 := by
  simp [epiCode, popDown_length, NL, NR]
theorem comp_length (ps : ℕ → ℕ) (S : Stmt) (off : ℕ) : (comp ps S off).length = len S := by
  induction S generalizing off with
  | seq S T ihS ihT => simp [comp, len, ihS, ihT]
  | ite a b S T ihS ihT => simp [comp, len, ihS, ihT] <;> omega
  | loop a b S ihS => simp [comp, len, ihS] <;> omega
  | call f => simp [comp, len, pushCode_length] <;> omega
  | _ => simp [comp, len]
def procStart : List Stmt → ℕ → ℕ → ℕ
  | [], off, _ => off
  | _ :: _, off, 0 => off
  | body :: rest, off, f + 1 => procStart rest (off + len body + 1) f
def procsCode (ps : ℕ → ℕ) (epi : ℕ) : List Stmt → ℕ → List Instr
  | [], _ => []
  | body :: rest, off => comp ps body off ++ [.jmp epi] ++ procsCode ps epi rest (off + len body + 1)
def procsLen : List Stmt → ℕ
  | [] => 0
  | body :: rest => len body + 1 + procsLen rest
theorem procsCode_length (ps : ℕ → ℕ) (epi : ℕ) (procs : List Stmt) (off : ℕ) :
    (procsCode ps epi procs off).length = procsLen procs := by
  induction procs generalizing off with
  | nil => rfl
  | cons b r ih => simp [procsCode, procsLen, ih, comp_length]; omega
def CodeAt (P : Program) (pos : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[pos + i]? = some code[i]
theorem CodeAt.append {P : Program} {pos : ℕ} {A B : List Instr} :
    CodeAt P pos (A ++ B) ↔ CodeAt P pos A ∧ CodeAt P (pos + A.length) B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rw [this, List.getElem_append_left hi]
    · have := h (A.length + i) (by simp; omega)
      rw [← Nat.add_assoc] at this
      rw [this, List.getElem_append_right (by omega)]
      simp
  · rintro ⟨hA, hB⟩ i hi
    by_cases hlt : i < A.length
    · rw [hA i hlt, List.getElem_append_left hlt]
    · have := hB (i - A.length) (by simp at hi; omega)
      rw [show pos + A.length + (i - A.length) = pos + i by omega] at this
      rw [this, List.getElem_append_right (by omega)]
theorem CodeAt.single {P : Program} {pos : ℕ} {x : Instr} :
    CodeAt P pos [x] ↔ P[pos]? = some x := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h i hi
    simp at hi; subst hi; simpa using h
theorem CodeAt.self (A B C : List Instr) : CodeAt (A ++ B ++ C) A.length B := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp [List.getElem?_append_left hi, hi]
theorem CodeAt.mono_left {A B : List Instr} {pos : ℕ} (C : List Instr) (h : CodeAt A pos B) :
    CodeAt (A ++ C) pos B := by
  intro i hi
  have := h i hi
  rw [List.getElem?_append_left]
  · exact this
  · by_contra hc
    push Not at hc
    rw [List.getElem?_eq_none hc] at this
    simp at this
theorem CodeAt.shift_right {A B : List Instr} {pos : ℕ} (C : List Instr) (h : CodeAt A pos B) :
    CodeAt (C ++ A) (C.length + pos) B := by
  intro i hi
  have := h i hi
  rw [Nat.add_assoc, List.getElem?_append_right (by omega)]
  simpa using this
theorem codeAt_procs (ps : ℕ → ℕ) (epi : ℕ) (procs : List Stmt) :
    ∀ (off f : ℕ) (body : Stmt), procs[f]? = some body →
      CodeAt (procsCode ps epi procs off) (procStart procs off f - off)
        (comp ps body (procStart procs off f) ++ [.jmp epi]) ∧
      off ≤ procStart procs off f ∧ procStart procs off f + len body < off + procsLen procs := by
  induction procs with
  | nil => intro off f body h; simp at h
  | cons b r ih =>
    intro off f body h
    cases f with
    | zero =>
      simp at h; subst h
      refine ⟨?_, by simp [procStart], ?_⟩
      · simp only [procStart, Nat.sub_self, procsCode]
        have := CodeAt.self [] (comp ps b off ++ [.jmp epi]) (procsCode ps epi r (off + len b + 1))
        simpa using this
      · simp [procStart, procsLen]; omega
    | succ f =>
      simp at h
      obtain ⟨h1, h2, h3⟩ := ih (off + len b + 1) f body h
      refine ⟨?_, ?_, ?_⟩
      · simp only [procStart, procsCode]
        have := CodeAt.shift_right (comp ps b off ++ [.jmp epi]) h1
        simp [comp_length] at this
        rw [show procStart r (off + len b + 1) f - off =
          len b + 1 + (procStart r (off + len b + 1) f - (off + len b + 1)) by omega]
        simpa [List.append_assoc] using this
      · simp [procStart]; omega
      · simp [procStart, procsLen]; omega
theorem codeAt_disp {P : Program} {pos : ℕ} :
    ∀ n, CodeAt P pos (dispCode n) → ∀ t < n,
      P[pos + 2 * t]? = some (.lit T1 ((t : ℤ) + 1)) ∧ P[pos + 2 * t + 1]? = some (.jlt RID T1 t) := by
  intro n
  induction n with
  | zero => intro _ t ht; omega
  | succ n ih =>
    intro h t ht
    rw [dispCode, CodeAt.append] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih h.1 t ht
    · subst ht
      have h2 := h.2
      rw [dispCode_length] at h2
      exact ⟨by simpa using h2 0 (by simp), by simpa using h2 1 (by simp)⟩
variable (Φ : CSP) (P : Program)
def Steps (σ σ' : State) : Prop := ∃ n, run Φ P σ n = σ'
variable {Φ P}
theorem Steps.refl (σ : State) : Steps Φ P σ σ := ⟨0, rfl⟩
theorem Steps.trans {σ₁ σ₂ σ₃ : State} (h₁ : Steps Φ P σ₁ σ₂) (h₂ : Steps Φ P σ₂ σ₃) :
    Steps Φ P σ₁ σ₃ := by
  obtain ⟨n, rfl⟩ := h₁
  obtain ⟨k, rfl⟩ := h₂
  exact ⟨k + n, by simp [run, Function.iterate_add_apply]⟩
theorem Steps.one (σ : State) : Steps Φ P σ (step Φ P σ) := ⟨1, rfl⟩
structure Nxt (σ τ : State) (pc : ℕ) (reg : ℕ → ℤ) (mem : ℤ → ℤ) (dt dor : ℕ) : Prop where
  out : τ.out = none
  pc : τ.pc = pc
  reg : τ.reg = reg
  mem : τ.mem = mem
  oracle : τ.oracle = σ.oracle + dor
  time : τ.time = σ.time + dt
section steps
variable {σ : State}
theorem nxt_lit {d : ℕ} {z : ℤ} (h : σ.out = none) (hp : P[σ.pc]? = some (.lit d z)) :
    Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d z) σ.mem (1 + bl z) 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_add {d a b : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.add d a b)) :
    Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d (σ.reg a + σ.reg b)) σ.mem
      (1 + bl (σ.reg a) + bl (σ.reg b) + bl (σ.reg a + σ.reg b)) 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_sub {d a b : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.sub d a b)) :
    Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d (σ.reg a - σ.reg b)) σ.mem
      (1 + bl (σ.reg a) + bl (σ.reg b) + bl (σ.reg a - σ.reg b)) 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_mul {d a b : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.mul d a b)) :
    Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d (σ.reg a * σ.reg b)) σ.mem
      ((1 + bl (σ.reg a) + bl (σ.reg b) + bl (σ.reg a * σ.reg b)) ^ 2) 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_load {d a : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.load d a)) :
    Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d (σ.mem (σ.reg a))) σ.mem
      (1 + bl (σ.reg a) + bl (σ.mem (σ.reg a))) 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_store {a b : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.store a b)) :
    Nxt σ (step Φ P σ) (σ.pc + 1) σ.reg (Function.update σ.mem (σ.reg a) (σ.reg b))
      (1 + bl (σ.reg a) + bl (σ.reg b)) 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_jmp {t : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.jmp t)) :
    Nxt σ (step Φ P σ) t σ.reg σ.mem 1 0 := by
  constructor <;> simp [step, h, hp]
theorem nxt_jlt {a b t : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.jlt a b t)) :
    Nxt σ (step Φ P σ) (if σ.reg a < σ.reg b then t else σ.pc + 1) σ.reg σ.mem
      (1 + bl (σ.reg a) + bl (σ.reg b)) 0 := by
  constructor <;> simp [step, h, hp]
theorem step_halt {a b : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.halt a b)) :
    (step Φ P σ).out = some (σ.reg a, σ.reg b) ∧ (step Φ P σ).oracle = σ.oracle ∧
      (step Φ P σ).time = σ.time + (1 + bl (σ.reg a) + bl (σ.reg b)) := by
  simp [step, h, hp]
theorem nxt_query {d c b : ℕ} (h : σ.out = none) (hp : P[σ.pc]? = some (.query d c b)) :
    ∃ v : ℤ, ∃ dt : ℕ, Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d v) σ.mem dt 1 ∧
      v = (if hc : 0 ≤ σ.reg c ∧ (σ.reg c).toNat < Φ.m then
        (if oracleAnswer Φ ⟨(σ.reg c).toNat, hc.2⟩ (fun j => σ.mem (σ.reg b + j)) then 1 else 0)
        else 0) ∧
      dt ≤ 1 + bl (σ.reg c) + bl (σ.reg b) +
        (if hc : 0 ≤ σ.reg c ∧ (σ.reg c).toNat < Φ.m then
          ∑ j ∈ Finset.range (Φ.scope ⟨(σ.reg c).toNat, hc.2⟩).card,
            (bl (σ.reg b + j) + bl (σ.mem (σ.reg b + j))) else 0) := by
  by_cases hc : 0 ≤ σ.reg c ∧ (σ.reg c).toNat < Φ.m
  · refine ⟨_, _, ?_, rfl, le_of_eq rfl⟩
    constructor <;> simp [step, h, hp, hc]
  · refine ⟨_, _, ?_, rfl, le_of_eq rfl⟩
    constructor <;> simp [step, h, hp, hc]
end steps
theorem bl_le_iff (z : ℤ) (k : ℕ) : bl z ≤ k ↔ z.natAbs < 2 ^ k := Nat.size_le
theorem bl_natCast_le (n : ℕ) : bl (n : ℤ) ≤ n := by
  rw [bl_le_iff]; simpa using (Nat.lt_two_pow_self (n := n))
theorem bl_mono {x y : ℤ} (h : x.natAbs ≤ y.natAbs) : bl x ≤ bl y := Nat.size_le_size h
theorem bl_addrS_le (W k : ℕ) (hk : k < 2 ^ (W + 6)) : bl (addrS k) ≤ W + 11 := by
  rw [bl_le_iff]
  have : (addrS k).natAbs = 16 * k + 1 := by unfold addrS; omega
  rw [this]
  have : 2 ^ (W + 11) = 2 ^ (W + 6) * 32 := by rw [pow_add, pow_add]; norm_num; ring
  omega
end Cmp
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
variable {Φ : CSP} {P : Program}
theorem addrS_succ (k : ℕ) : addrS (k + 1) = addrS k + -16 := by unfold addrS; push_cast; ring
theorem addrS_neg (k : ℕ) : addrS k < 0 := by unfold addrS; omega
theorem addrA_neg (j i : ℕ) : addrA j i < 0 := by unfold addrA; omega
theorem addrS_inj {k k' : ℕ} (h : addrS k = addrS k') : k = k' := by unfold addrS at h; omega
theorem addrS_ne_addrA (k j i : ℕ) (hj : 1 ≤ j) (hj' : j < 16) : addrS k ≠ addrA j i := by
  unfold addrS addrA; omega
theorem addrA_inj {j i j' i' : ℕ} (hj : j < 16) (hj' : j' < 16) (h : addrA j i = addrA j' i') :
    j = j' ∧ i = i' := by unfold addrA at h; omega
theorem bl_addrS_mono {k k' : ℕ} (h : k ≤ k') : bl (addrS k) ≤ bl (addrS k') := by
  apply bl_mono; unfold addrS; omega
theorem bl_16 : bl (16 : ℤ) = 5 := by decide
theorem bl_m16 : bl (-16 : ℤ) = 5 := by decide
theorem lt_NL_ne {d : ℕ} (h : d < NL) :
    d ≠ SPA ∧ d ≠ RNA ∧ d ≠ RNN ∧ d ≠ T1 ∧ d ≠ T2 ∧ d ≠ RID := by
  simp only [NL] at h; simp only [SPA, RNA, RNN, T1, T2, RID]; omega
theorem push_run (k0 β : ℕ) (hβ : 5 ≤ β) :
    ∀ n, n ≤ NL → ∀ (σ : State) (pos : ℕ), CodeAt P pos (pushCode n) → σ.pc = pos →
      σ.out = none → σ.reg SPA = addrS k0 → σ.reg RNN = -16 →
      (∀ i < n, bl (σ.reg i) ≤ β) → bl (addrS (k0 + n)) ≤ β →
      ∃ τ, Steps Φ P σ τ ∧ τ.pc = pos + 2 * n ∧ τ.out = none ∧ τ.reg SPA = addrS (k0 + n) ∧
        (∀ r, r ≠ SPA → τ.reg r = σ.reg r) ∧
        (∀ i < n, τ.mem (addrS (k0 + i)) = σ.reg i) ∧
        (∀ z, (∀ i < n, z ≠ addrS (k0 + i)) → τ.mem z = σ.mem z) ∧
        τ.oracle = σ.oracle ∧ τ.time ≤ σ.time + n * (2 * (1 + 3 * β)) := by
  intro n
  induction n with
  | zero =>
    intro _ σ pos _ hpc hout hspa _ _ _
    exact ⟨σ, Steps.refl σ, by simp [hpc], hout, by simpa using hspa, fun _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl, by simp⟩
  | succ n ih =>
    intro hn σ pos hcode hpc hout hspa hrnn hb hbk
    rw [pushCode, CodeAt.append, pushCode_length] at hcode
    obtain ⟨τ, hst, hpc', hout', hspa', hreg', hmem1, hmem2, hor, htime⟩ :=
      ih (by omega) σ pos hcode.1 hpc hout hspa hrnn (fun i hi => hb i (by omega))
        (le_trans (bl_addrS_mono (by omega)) hbk)
    have h2 := hcode.2
    have hp1 : P[τ.pc]? = some (.store SPA n) := by
      rw [hpc']; simpa using h2 0 (by simp)
    have hn' := (lt_NL_ne (show n < NL by omega)).1
    have N1 := nxt_store (Φ := Φ) hout' hp1
    set τ1 := step Φ P τ
    have hp2 : P[τ1.pc]? = some (.add SPA SPA RNN) := by
      rw [N1.pc, hpc']; simpa [Nat.add_assoc] using h2 1 (by simp)
    have N2 := nxt_add (Φ := Φ) N1.out hp2
    set τ2 := step Φ P τ1
    have hRNN : τ.reg RNN = -16 := by rw [hreg' RNN (by simp [RNN, SPA])]; exact hrnn
    refine ⟨τ2, hst.trans ((Steps.one τ).trans (Steps.one τ1)), ?_, N2.out, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [N2.pc, N1.pc, hpc']; ring
    · rw [N2.reg, N1.reg, hspa', hRNN, Function.update_self,
        show k0 + (n + 1) = (k0 + n) + 1 by omega, addrS_succ]
    · intro r hr
      rw [N2.reg, Function.update_of_ne hr, N1.reg, hreg' r hr]
    · intro i hi
      rw [N2.mem, N1.mem, hspa']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [Function.update_of_ne (fun h => by have := addrS_inj h; omega), hmem1 i hi]
      · subst hi; rw [Function.update_self, hreg' i hn']
    · intro z hz
      rw [N2.mem, N1.mem, hspa', Function.update_of_ne (hz n (by omega))]
      exact hmem2 z (fun i hi => hz i (by omega))
    · rw [N2.oracle, N1.oracle, hor]; simp
    · rw [N2.time, N1.time, N1.reg]
      have hs1 : bl (τ.reg SPA) ≤ β := by
        rw [hspa']; exact le_trans (bl_addrS_mono (by omega)) hbk
      have hs2 : bl (τ.reg n) ≤ β := by rw [hreg' n hn']; exact hb n (by omega)
      have hs3 : bl (τ.reg RNN) = 5 := by rw [hRNN]; decide
      have hs4 : bl (τ.reg SPA + τ.reg RNN) ≤ β := by
        rw [hspa', hRNN, ← addrS_succ]
        simpa [Nat.add_assoc] using hbk
      have e : (n + 1) * (2 * (1 + 3 * β)) = n * (2 * (1 + 3 * β)) + 2 * (1 + 3 * β) := by ring
      omega
theorem pop_run (k0 β : ℕ) (hβ : 5 ≤ β) :
    ∀ n, NR + n ≤ NL → ∀ (σ : State) (pos : ℕ), CodeAt P pos (popDown n) → σ.pc = pos →
      σ.out = none → σ.reg SPA = addrS (k0 + NR + n) → σ.reg RNA = 16 →
      (∀ i < n, bl (σ.mem (addrS (k0 + NR + i))) ≤ β) → bl (addrS (k0 + NR + n)) ≤ β →
      ∃ τ, Steps Φ P σ τ ∧ τ.pc = pos + 2 * n ∧ τ.out = none ∧ τ.reg SPA = addrS (k0 + NR) ∧
        (∀ i, NR ≤ i → i < NR + n → τ.reg i = σ.mem (addrS (k0 + i))) ∧
        (∀ r, r ≠ SPA → (r < NR ∨ NR + n ≤ r) → τ.reg r = σ.reg r) ∧
        τ.mem = σ.mem ∧ τ.oracle = σ.oracle ∧ τ.time ≤ σ.time + n * (2 * (1 + 3 * β)) := by
  intro n
  induction n with
  | zero =>
    intro _ σ pos _ hpc hout hspa _ _ _
    exact ⟨σ, Steps.refl σ, by simp [hpc], hout, by simpa using hspa,
      fun i h1 h2 => absurd h2 (by omega), fun _ _ _ => rfl, rfl, rfl, by simp⟩
  | succ n ih =>
    intro hn σ pos hcode hpc hout hspa hrna hb hbk
    rw [popDown, CodeAt.append] at hcode
    have h1 := hcode.1
    have hp1 : P[σ.pc]? = some (.add SPA SPA RNA) := by rw [hpc]; simpa using h1 0 (by simp)
    have N1 := nxt_add (Φ := Φ) hout hp1
    set τ1 := step Φ P σ
    have hp2 : P[τ1.pc]? = some (.load (NR + n) SPA) := by
      rw [N1.pc, hpc]; simpa using h1 1 (by simp)
    have N2 := nxt_load (Φ := Φ) N1.out hp2
    set τ2 := step Φ P τ1
    have hne : NR + n ≠ SPA := (lt_NL_ne (show NR + n < NL by omega)).1
    have hsp1 : τ1.reg SPA = addrS (k0 + NR + n) := by
      rw [N1.reg, Function.update_self, hspa, hrna]
      unfold addrS; push_cast; ring
    have hτ2spa : τ2.reg SPA = addrS (k0 + NR + n) := by
      rw [N2.reg, Function.update_of_ne hne.symm, hsp1]
    have hτ2rna : τ2.reg RNA = 16 := by
      rw [N2.reg, Function.update_of_ne (by simp only [RNA, NR, NL] at hn ⊢; omega), N1.reg,
        Function.update_of_ne (by simp [RNA, SPA]), hrna]
    have hτ2mem : τ2.mem = σ.mem := by rw [N2.mem, N1.mem]
    have hpos : τ2.pc = pos + 2 := by rw [N2.pc, N1.pc, hpc]
    obtain ⟨τ, hst, hpc', hout', hspa', hreg1, hreg2, hmem, hor, htime⟩ :=
      ih (by omega) τ2 (pos + 2) (by simpa using hcode.2) hpos N2.out hτ2spa hτ2rna
        (fun i hi => by rw [hτ2mem]; exact hb i (by omega))
        (le_trans (bl_addrS_mono (by omega)) hbk)
    have hτ2n : τ2.reg (NR + n) = σ.mem (addrS (k0 + NR + n)) := by
      rw [N2.reg, Function.update_self, hsp1, N1.mem]
    refine ⟨τ, (Steps.one σ).trans ((Steps.one τ1).trans hst), ?_, hout', hspa', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpc']; ring
    · intro i hi1 hi2
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < NR + n + 1 by omega) with hi | hi
      · rw [hreg1 i hi1 hi, hτ2mem]
      · subst hi
        rw [hreg2 _ hne (Or.inr le_rfl), hτ2n, Nat.add_assoc]
    · intro r hr hr2
      rw [hreg2 r hr (by omega), N2.reg, Function.update_of_ne (by omega), N1.reg,
        Function.update_of_ne hr]
    · rw [hmem, hτ2mem]
    · rw [hor, N2.oracle, N1.oracle]; simp
    · rw [N2.time, N1.time] at htime
      have hs1 : bl (σ.reg SPA) ≤ β := by rw [hspa]; exact hbk
      have hs2 : bl (σ.reg RNA) = 5 := by rw [hrna]; decide
      have hs3 : bl (σ.reg SPA + σ.reg RNA) ≤ β := by
        have := hsp1; rw [N1.reg, Function.update_self] at this; rw [this]
        exact le_trans (bl_addrS_mono (by omega)) hbk
      have hs4 : bl (τ1.reg SPA) ≤ β := by
        rw [hsp1]; exact le_trans (bl_addrS_mono (by omega)) hbk
      have hs5 : bl (τ1.mem (τ1.reg SPA)) ≤ β := by
        rw [hsp1, N1.mem]; exact hb n (by omega)
      have e : (n + 1) * (2 * (1 + 3 * β)) = n * (2 * (1 + 3 * β)) + 2 * (1 + 3 * β) := by ring
      omega
theorem disp_run (B pos v β : ℕ) (hcode : CodeAt P pos (dispCode B)) (hv : v < B) (hβ : B ≤ β) :
    ∀ d t, v - t = d → t ≤ v → ∀ σ : State, σ.pc = pos + 2 * t → σ.out = none →
      σ.reg RID = v →
      ∃ τ, Steps Φ P σ τ ∧ τ.pc = v ∧ τ.out = none ∧ (∀ r, r ≠ T1 → τ.reg r = σ.reg r) ∧
        τ.mem = σ.mem ∧ τ.oracle = σ.oracle ∧
        τ.time ≤ σ.time + (v + 1 - t) * (2 * (1 + 3 * β)) := by
  intro d
  induction d with
  | zero =>
    intro t hd ht σ hpc hout hrid
    have htv : t = v := by omega
    subst htv
    obtain ⟨c1, c2⟩ := codeAt_disp B hcode t hv
    have N1 := nxt_lit (Φ := Φ) hout (by rw [hpc]; exact c1)
    set τ1 := step Φ P σ
    have N2 := nxt_jlt (Φ := Φ) N1.out (by rw [N1.pc, hpc]; exact c2)
    set τ2 := step Φ P τ1
    have hr1 : τ1.reg RID = t := by
      rw [N1.reg, Function.update_of_ne (by simp [RID, T1]), hrid]
    have hr2 : τ1.reg T1 = (t : ℤ) + 1 := by rw [N1.reg, Function.update_self]
    have hlt : τ1.reg RID < τ1.reg T1 := by rw [hr1, hr2]; omega
    refine ⟨τ2, (Steps.one σ).trans (Steps.one τ1), ?_, N2.out, ?_, ?_, ?_, ?_⟩
    · rw [N2.pc, if_pos hlt]
    · intro r hr; rw [N2.reg, N1.reg, Function.update_of_ne hr]
    · rw [N2.mem, N1.mem]
    · rw [N2.oracle, N1.oracle]; simp
    · rw [N2.time, N1.time, hr1, hr2]
      have hb1 : bl ((t : ℤ) + 1) ≤ β := by
        have := bl_natCast_le (t + 1); push_cast at this; omega
      have hb2 : bl (t : ℤ) ≤ β := by have := bl_natCast_le t; omega
      have e : t + 1 - t = 1 := by omega
      rw [e]; omega
  | succ d ih =>
    intro t hd ht σ hpc hout hrid
    have htv : t < v := by omega
    obtain ⟨c1, c2⟩ := codeAt_disp B hcode t (by omega)
    have N1 := nxt_lit (Φ := Φ) hout (by rw [hpc]; exact c1)
    set τ1 := step Φ P σ
    have N2 := nxt_jlt (Φ := Φ) N1.out (by rw [N1.pc, hpc]; exact c2)
    set τ2 := step Φ P τ1
    have hr1 : τ1.reg RID = v := by
      rw [N1.reg, Function.update_of_ne (by simp [RID, T1]), hrid]
    have hr2 : τ1.reg T1 = (t : ℤ) + 1 := by rw [N1.reg, Function.update_self]
    have hlt : ¬ τ1.reg RID < τ1.reg T1 := by rw [hr1, hr2]; omega
    have hpc2 : τ2.pc = pos + 2 * (t + 1) := by rw [N2.pc, if_neg hlt, N1.pc, hpc]; ring
    have hrid2 : τ2.reg RID = v := by rw [N2.reg, hr1]
    obtain ⟨τ, hst, hpc', hout', hreg, hmem, hor, htime⟩ :=
      ih (t + 1) (by omega) (by omega) τ2 hpc2 N2.out hrid2
    refine ⟨τ, (Steps.one σ).trans ((Steps.one τ1).trans hst), hpc', hout', ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hreg r hr, N2.reg, N1.reg, Function.update_of_ne hr]
    · rw [hmem, N2.mem, N1.mem]
    · rw [hor, N2.oracle, N1.oracle]; simp
    · rw [N2.time, N1.time, hr1, hr2] at htime
      have hb1 : bl ((t : ℤ) + 1) ≤ β := by
        have := bl_natCast_le (t + 1); push_cast at this; omega
      have hb2 : bl (v : ℤ) ≤ β := by have := bl_natCast_le v; omega
      have e : v + 1 - t = (v + 1 - (t + 1)) + 1 := by omega
      rw [e, Nat.add_mul]
      omega

end Cmp
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
structure Rel (W : ℕ) (s : St) (σ : State) : Prop where
  out : σ.out = none
  loc : ∀ i < NL, σ.reg i = s.loc i
  locb : ∀ i < NL, bl (s.loc i) ≤ W + 1
  spa : σ.reg SPA = addrS (s.depth * (NL + 1))
  rna : σ.reg RNA = 16
  rnn : σ.reg RNN = -16
  raw : ∀ z : ℤ, 0 ≤ z → σ.mem z = s.raw z
  rawb : ∀ z : ℤ, 0 ≤ z → bl (s.raw z) ≤ W + 1
  arr : ∀ j i : ℕ, 1 ≤ j → j < NA → σ.mem (addrA j i) = s.arr j i
  arrb : ∀ j i : ℕ, 1 ≤ j → j < NA → bl (s.arr j i) ≤ W + 1
def SP (k : ℕ) (σ σ' : State) : Prop := ∀ k' < k, σ'.mem (addrS k') = σ.mem (addrS k')
def cI (W B : ℕ) : ℕ := (3 * (W + B + 12) + 1) ^ 2
def G (W B : ℕ) : ℕ := (2 * B + 300) * cI W B
variable (Φ : CSP) (P : Program) (W B : ℕ)
def Post (s s' : St) (σ : State) (pc : ℕ) : Prop :=
  ∃ σ', Steps Φ P σ σ' ∧ σ'.pc = pc ∧ Rel W s' σ' ∧ σ'.oracle + s.oracle = σ.oracle + s'.oracle ∧
    σ'.time + G W B * s.ops ≤ σ.time + G W B * s'.ops ∧ SP (s.depth * (NL + 1)) σ σ'
variable {Φ P W B}
theorem cI_le_G : cI W B ≤ G W B := by
  unfold G; exact Nat.le_mul_of_pos_left _ (by omega)
theorem le_cI (x : ℕ) (h : x ≤ 1 + 3 * (W + B + 12)) : x ≤ cI W B := by
  unfold cI
  calc x ≤ 1 + 3 * (W + B + 12) := h
    _ ≤ (1 + 3 * (W + B + 12)) ^ 2 := Nat.le_self_pow (n := 2) (by norm_num) _
    _ = _ := by ring
theorem sq_le_cI (x : ℕ) (h : x ≤ 1 + 3 * (W + B + 12)) : x ^ 2 ≤ cI W B := by
  unfold cI
  calc x ^ 2 ≤ (1 + 3 * (W + B + 12)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = _ := by ring
theorem u_le_cI : 2 * (1 + 3 * (W + B + 12)) ≤ cI W B := by
  unfold cI
  have h : 2 ≤ 3 * (W + B + 12) + 1 := by omega
  calc 2 * (1 + 3 * (W + B + 12)) = 2 * (3 * (W + B + 12) + 1) := by ring
    _ ≤ (3 * (W + B + 12) + 1) * (3 * (W + B + 12) + 1) := Nat.mul_le_mul_right _ h
    _ = _ := by ring
theorem post_one {s s' : St} {σ τ : State} {pc : ℕ} (hst : Steps Φ P σ τ) (hpc : τ.pc = pc)
    (hR : Rel W s' τ) (hor : τ.oracle + s.oracle = σ.oracle + s'.oracle)
    (ht : τ.time ≤ σ.time + G W B) (hops : s'.ops = s.ops + 1)
    (hsp : SP (s.depth * (NL + 1)) σ τ) : Post Φ P W B s s' σ pc := by
  refine ⟨τ, hst, hpc, hR, hor, ?_, hsp⟩
  rw [hops, Nat.mul_add]; omega
theorem Rel.setLoc' {s : St} {σ τ : State} {d : ℕ} {v : ℤ} (hR : Rel W s σ) (hd : d < NL)
    (hv : bl v ≤ W + 1) (hout : τ.out = none)
    (hreg : ∀ r, r ≠ T1 → r ≠ T2 → τ.reg r = Function.update σ.reg d v r) (hmem : τ.mem = σ.mem) :
    Rel W ((s.setLoc d v).tick) τ := by
  have hne := lt_NL_ne hd
  refine ⟨hout, ?_, ?_, ?_, ?_, ?_, ?_, hR.rawb, ?_, hR.arrb⟩
  · intro i hi
    have := lt_NL_ne hi
    rw [hreg i this.2.2.2.1 this.2.2.2.2.1]
    simp only [St.tick, St.setLoc, Function.update_apply]
    split_ifs <;> simp [hR.loc i hi]
  · intro i hi
    simp only [St.tick, St.setLoc, Function.update_apply]
    split_ifs
    · exact hv
    · exact hR.locb i hi
  · rw [hreg _ (by simp [SPA, T1]) (by simp [SPA, T2]), Function.update_of_ne hne.1.symm, hR.spa]
    rfl
  · rw [hreg _ (by simp [RNA, T1]) (by simp [RNA, T2]), Function.update_of_ne hne.2.1.symm, hR.rna]
  · rw [hreg _ (by simp [RNN, T1]) (by simp [RNN, T2]), Function.update_of_ne hne.2.2.1.symm,
      hR.rnn]
  · intro z hz; rw [hmem]; exact hR.raw z hz
  · intro j i h1 h2; rw [hmem]; exact hR.arr j i h1 h2
theorem Rel.congr {s s' : St} {σ : State} (hR : Rel W s σ) (hl : s'.loc = s.loc)
    (hr : s'.raw = s.raw) (ha : s'.arr = s.arr) (hd : s'.depth = s.depth) : Rel W s' σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR
  rw [← hl] at h2 h3; rw [← hr] at h7 h8; rw [← ha] at h9 h10; rw [← hd] at h4
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
theorem Rel.tick {s : St} {σ : State} (hR : Rel W s σ) : Rel W s.tick σ :=
  hR.congr rfl rfl rfl rfl
theorem codeAt1 {pos : ℕ} {x : Instr} {σ : State} (hc : CodeAt P pos [x]) (hpc : σ.pc = pos) :
    P[σ.pc]? = some x := by rw [hpc]; exact CodeAt.single.1 hc
section cases
variable {s : St} {σ : State} {off : ℕ}
theorem case_lit {d : ℕ} {z : ℤ} (hd : d < NL) (hz : bl z ≤ W) (hc : CodeAt P off [.lit d z])
    (hR : Rel W s σ) (hpc : σ.pc = off) : Post Φ P W B s ((s.setLoc d z).tick) σ (off + 1) := by
  have N := nxt_lit (Φ := Φ) hR.out (codeAt1 hc hpc)
  refine post_one (Steps.one σ) (by rw [N.pc, hpc]) ?_ (by rw [N.oracle]; simp [St.tick, St.setLoc])
    ?_ (by simp [St.tick, St.setLoc]) (fun k _ => by rw [N.mem])
  · exact hR.setLoc' hd (by omega) N.out (fun r _ _ => by rw [N.reg]) N.mem
  · rw [N.time]; have := le_trans (le_cI (W := W) (B := B) (1 + bl z) (by omega)) cI_le_G; omega
theorem case_arith {d a b : ℕ} {v : ℤ} (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl v ≤ W + 1) (hR : Rel W s σ) (hpc : σ.pc = off)
    (hN : ∃ dt, Nxt σ (step Φ P σ) (σ.pc + 1) (Function.update σ.reg d v) σ.mem dt 0 ∧
      dt ≤ (1 + bl (s.loc a) + bl (s.loc b) + bl v) ^ 2) :
    Post Φ P W B s ((s.setLoc d v).tick) σ (off + 1) := by
  obtain ⟨dt, N, hdt⟩ := hN
  refine post_one (Steps.one σ) (by rw [N.pc, hpc]) ?_ (by rw [N.oracle]; simp [St.tick, St.setLoc])
    ?_ (by simp [St.tick, St.setLoc]) (fun k _ => by rw [N.mem])
  · exact hR.setLoc' hd hz N.out (fun r _ _ => by rw [N.reg]) N.mem
  · rw [N.time]
    have := le_trans (sq_le_cI (W := W) (B := B) (1 + bl (s.loc a) + bl (s.loc b) + bl v)
      (by have := hR.locb a ha; have := hR.locb b hb; omega)) cI_le_G
    omega
theorem case_add {d a b : ℕ} (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a + s.loc b) ≤ W) (hc : CodeAt P off [.add d a b]) (hR : Rel W s σ)
    (hpc : σ.pc = off) : Post Φ P W B s ((s.setLoc d (s.loc a + s.loc b)).tick) σ (off + 1) := by
  refine case_arith (a := a) (b := b) hd ha hb (by omega) hR hpc ?_
  have N := nxt_add (Φ := Φ) hR.out (codeAt1 hc hpc)
  rw [hR.loc a ha, hR.loc b hb] at N
  exact ⟨_, N, Nat.le_self_pow (n := 2) (by norm_num) _⟩
theorem case_sub {d a b : ℕ} (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a - s.loc b) ≤ W) (hc : CodeAt P off [.sub d a b]) (hR : Rel W s σ)
    (hpc : σ.pc = off) : Post Φ P W B s ((s.setLoc d (s.loc a - s.loc b)).tick) σ (off + 1) := by
  refine case_arith (a := a) (b := b) hd ha hb (by omega) hR hpc ?_
  have N := nxt_sub (Φ := Φ) hR.out (codeAt1 hc hpc)
  rw [hR.loc a ha, hR.loc b hb] at N
  exact ⟨_, N, Nat.le_self_pow (n := 2) (by norm_num) _⟩
theorem case_mul {d a b : ℕ} (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a * s.loc b) ≤ W) (hc : CodeAt P off [.mul d a b]) (hR : Rel W s σ)
    (hpc : σ.pc = off) : Post Φ P W B s ((s.setLoc d (s.loc a * s.loc b)).tick) σ (off + 1) := by
  refine case_arith (a := a) (b := b) hd ha hb (by omega) hR hpc ?_
  have N := nxt_mul (Φ := Φ) hR.out (codeAt1 hc hpc)
  rw [hR.loc a ha, hR.loc b hb] at N
  exact ⟨_, N, le_rfl⟩
theorem case_rload {d a : ℕ} (hd : d < NL) (ha : a < NL) (h0 : 0 ≤ s.loc a)
    (hc : CodeAt P off [.load d a]) (hR : Rel W s σ)
    (hpc : σ.pc = off) : Post Φ P W B s ((s.setLoc d (s.raw (s.loc a))).tick) σ (off + 1) := by
  refine case_arith (a := a) (b := a) hd ha ha (hR.rawb _ h0) hR hpc ?_
  have N := nxt_load (Φ := Φ) hR.out (codeAt1 hc hpc)
  rw [hR.loc a ha, hR.raw _ h0] at N
  refine ⟨_, N, le_trans ?_ (Nat.le_self_pow (n := 2) (by norm_num) _)⟩
  omega
theorem case_rstore {a b : ℕ} (ha : a < NL) (hb : b < NL) (h0 : 0 ≤ s.loc a)
    (hc : CodeAt P off [.store a b]) (hR : Rel W s σ)
    (hpc : σ.pc = off) : Post Φ P W B s ((s.setRaw (s.loc a) (s.loc b)).tick) σ (off + 1) := by
  have N := nxt_store (Φ := Φ) hR.out (codeAt1 hc hpc)
  rw [hR.loc a ha, hR.loc b hb] at N
  refine post_one (Steps.one σ) (by rw [N.pc, hpc]) ?_ (by rw [N.oracle]; simp [St.tick, St.setRaw])
    ?_ (by simp [St.tick, St.setRaw]) ?_
  · refine ⟨N.out, fun i hi => by rw [N.reg, hR.loc i hi]; rfl, hR.locb, by rw [N.reg, hR.spa]; rfl,
      by rw [N.reg, hR.rna], by rw [N.reg, hR.rnn], ?_, ?_, ?_, hR.arrb⟩
    · intro z hz
      simp only [N.mem, St.tick, St.setRaw, Function.update_apply]
      split_ifs
      · rfl
      · exact hR.raw z hz
    · intro z hz
      simp only [St.tick, St.setRaw, Function.update_apply]
      split_ifs
      · exact hR.locb b hb
      · exact hR.rawb z hz
    · intro j i h1 h2
      rw [N.mem, Function.update_of_ne (by have := addrA_neg j i; omega)]
      exact hR.arr j i h1 h2
  · rw [N.time]
    have := le_trans (le_cI (W := W) (B := B) (1 + bl (s.loc a) + bl (s.loc b))
      (by have := hR.locb a ha; have := hR.locb b hb; omega)) cI_le_G
    omega
  · intro k _
    rw [N.mem, Function.update_of_ne (by have := addrS_neg k; omega)]
end cases
end Cmp
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
variable {Φ : CSP} {P : Program} {W B : ℕ}
theorem bl_m16_mul {x : ℤ} (hx : bl x ≤ W + 1) : bl (-16 * x) ≤ W + 5 := by
  rw [bl_le_iff] at hx ⊢
  rw [pow_add] at hx ⊢; norm_num at hx ⊢; omega
theorem bl_addr_le {x : ℤ} {j : ℕ} (hj : j < 16) (h0 : 0 ≤ x) (hx : bl x ≤ W + 1) :
    bl (-16 * x + -((j : ℤ) + 1)) ≤ W + 6 := by
  rw [bl_le_iff] at hx ⊢
  have e1 : 2 ^ (W + 6) = 2 ^ (W + 1) * 32 := by
    rw [show W + 6 = (W + 1) + 5 by omega, pow_add]; norm_num
  rw [e1]; omega
theorem bl_mj {j : ℕ} (hj : j < 16) : bl (-((j : ℤ) + 1)) ≤ 5 := by
  rw [bl_le_iff]; norm_num; omega
section cases
variable {s : St} {σ : State} {off : ℕ}
theorem addr_run {j a : ℕ} {last : Instr} (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL)
    (h0 : 0 ≤ s.loc a) (hc : CodeAt P off [.mul T1 RNN a, .lit T2 (-((j : ℤ) + 1)), .add T1 T1 T2, last])
    (hR : Rel W s σ) (hpc : σ.pc = off) :
    ∃ τ, Steps Φ P σ τ ∧ τ.pc = off + 3 ∧ τ.out = none ∧ P[τ.pc]? = some last ∧
      τ.reg T1 = addrA j (s.loc a).toNat ∧ (∀ r, r ≠ T1 → r ≠ T2 → τ.reg r = σ.reg r) ∧
      τ.mem = σ.mem ∧ τ.oracle = σ.oracle ∧ τ.time ≤ σ.time + 3 * cI W B := by
  have c0 : P[off]? = some (.mul T1 RNN a) := by simpa using hc 0 (by simp)
  have c1 : P[off + 1]? = some (.lit T2 (-((j : ℤ) + 1))) := by simpa using hc 1 (by simp)
  have c2 : P[off + 2]? = some (.add T1 T1 T2) := by simpa using hc 2 (by simp)
  have c3 : P[off + 3]? = some last := by simpa using hc 3 (by simp)
  have hne := lt_NL_ne ha
  have N1 := nxt_mul (Φ := Φ) hR.out (by rw [hpc]; exact c0)
  set τ1 := step Φ P σ
  have N2 := nxt_lit (Φ := Φ) N1.out (by rw [N1.pc, hpc]; exact c1)
  set τ2 := step Φ P τ1
  have N3 := nxt_add (Φ := Φ) N2.out (by rw [N2.pc, N1.pc, hpc]; exact c2)
  set τ3 := step Φ P τ2
  have hx := hR.loc a ha
  have hr1 : τ1.reg T1 = -16 * s.loc a := by
    rw [N1.reg, Function.update_self, hR.rnn, hx]
  have hr2T1 : τ2.reg T1 = -16 * s.loc a := by
    rw [N2.reg, Function.update_of_ne (by simp [T1, T2]), hr1]
  have hr2T2 : τ2.reg T2 = -((j : ℤ) + 1) := by rw [N2.reg, Function.update_self]
  have hr3 : τ3.reg T1 = addrA j (s.loc a).toNat := by
    rw [N3.reg, Function.update_self, hr2T1, hr2T2]; unfold addrA; omega
  refine ⟨τ3, (Steps.one σ).trans ((Steps.one τ1).trans (Steps.one τ2)), ?_, N3.out, ?_, hr3,
    ?_, ?_, ?_, ?_⟩
  · rw [N3.pc, N2.pc, N1.pc, hpc]
  · rw [N3.pc, N2.pc, N1.pc, hpc]; exact c3
  · intro r h1 h2
    rw [N3.reg, Function.update_of_ne h1, N2.reg, Function.update_of_ne h2, N1.reg,
      Function.update_of_ne h1]
  · rw [N3.mem, N2.mem, N1.mem]
  · rw [N3.oracle, N2.oracle, N1.oracle]; simp
  · rw [N3.time, N2.time, N1.time]
    have hlb := hR.locb a ha
    have b1 : bl (σ.reg RNN) = 5 := by rw [hR.rnn]; decide
    have b2 : bl (σ.reg a) ≤ W + 1 := by rw [hx]; exact hlb
    have b3 : bl (σ.reg RNN * σ.reg a) ≤ W + 5 := by rw [hR.rnn, hx]; exact bl_m16_mul hlb
    have b4 : bl (τ2.reg T1) ≤ W + 5 := by rw [hr2T1]; exact bl_m16_mul hlb
    have b5 : bl (τ2.reg T2) ≤ 5 := by rw [hr2T2]; exact bl_mj (by simp [NA] at hj; omega)
    have b6 : bl (τ2.reg T1 + τ2.reg T2) ≤ W + 6 := by
      rw [hr2T1, hr2T2]; exact bl_addr_le (by simp [NA] at hj; omega) h0 hlb
    have b7 := bl_mj (by simp [NA] at hj; omega : j < 16)
    have e1 := sq_le_cI (W := W) (B := B) (1 + bl (σ.reg RNN) + bl (σ.reg a) +
      bl (σ.reg RNN * σ.reg a)) (by omega)
    have e2 := le_cI (W := W) (B := B) (1 + bl (-((j : ℤ) + 1))) (by omega)
    have e3 := le_cI (W := W) (B := B) (1 + bl (τ2.reg T1) + bl (τ2.reg T2) +
      bl (τ2.reg T1 + τ2.reg T2)) (by omega)
    omega
theorem case_aload {d j a : ℕ} (hd : d < NL) (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL)
    (h0 : 0 ≤ s.loc a)
    (hc : CodeAt P off [.mul T1 RNN a, .lit T2 (-((j : ℤ) + 1)), .add T1 T1 T2, .load d T1])
    (hR : Rel W s σ) (hpc : σ.pc = off) :
    Post Φ P W B s ((s.setLoc d (s.arr j (s.loc a).toNat)).tick) σ (off + 4) := by
  obtain ⟨τ, hst, hpc', hout, hp, hT1, hreg, hmem, hor, ht⟩ := addr_run (B := B) hj1 hj ha h0 hc hR hpc
  have N := nxt_load (Φ := Φ) hout hp
  have hval : τ.mem (τ.reg T1) = s.arr j (s.loc a).toNat := by
    rw [hT1, hmem, hR.arr j _ hj1 hj]
  have hne := lt_NL_ne hd
  refine post_one (hst.trans (Steps.one τ)) (by rw [N.pc, hpc']) ?_
    (by rw [N.oracle, hor]; simp [St.tick, St.setLoc]) ?_ (by simp [St.tick, St.setLoc]) ?_
  · refine hR.setLoc' hd (hR.arrb j _ hj1 hj) N.out (fun r h1 h2 => ?_) (by rw [N.mem, hmem])
    rw [N.reg, hval, Function.update_apply, Function.update_apply, hreg r h1 h2]
  · rw [N.time, hval, hT1]
    have b1 : bl (addrA j (s.loc a).toNat) ≤ W + 6 := by
      have := bl_addr_le (W := W) (show j < 16 by simp [NA] at hj; omega) h0 (hR.locb a ha)
      convert this using 2; unfold addrA; omega
    have e := le_cI (W := W) (B := B) (1 + bl (addrA j (s.loc a).toNat) + bl (s.arr j (s.loc a).toNat))
      (by have := hR.arrb j (s.loc a).toNat hj1 hj; omega)
    have : 4 * cI W B ≤ G W B := by unfold G; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · intro k _; rw [N.mem, hmem]
theorem case_astore {j a b : ℕ} (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL) (hb : b < NL)
    (h0 : 0 ≤ s.loc a)
    (hc : CodeAt P off [.mul T1 RNN a, .lit T2 (-((j : ℤ) + 1)), .add T1 T1 T2, .store T1 b])
    (hR : Rel W s σ) (hpc : σ.pc = off) :
    Post Φ P W B s ((s.setArr j (s.loc a).toNat (s.loc b)).tick) σ (off + 4) := by
  obtain ⟨τ, hst, hpc', hout, hp, hT1, hreg, hmem, hor, ht⟩ := addr_run (B := B) hj1 hj ha h0 hc hR hpc
  have N := nxt_store (Φ := Φ) hout hp
  have hneb := lt_NL_ne hb
  have hb' : τ.reg b = s.loc b := by rw [hreg b hneb.2.2.2.1 hneb.2.2.2.2.1, hR.loc b hb]
  rw [hT1, hb'] at N
  have hj16 : j < 16 := by simp [NA] at hj; omega
  refine post_one (hst.trans (Steps.one τ)) (by rw [N.pc, hpc']) ?_
    (by rw [N.oracle, hor]; simp [St.tick, St.setArr]) ?_ (by simp [St.tick, St.setArr]) ?_
  · refine ⟨N.out, fun i hi => ?_, hR.locb, ?_, ?_, ?_, ?_, hR.rawb, ?_, ?_⟩
    · have := lt_NL_ne hi
      rw [N.reg, hreg i this.2.2.2.1 this.2.2.2.2.1, hR.loc i hi]; rfl
    · rw [N.reg, hreg _ (by simp [SPA, T1]) (by simp [SPA, T2]), hR.spa]; rfl
    · rw [N.reg, hreg _ (by simp [RNA, T1]) (by simp [RNA, T2]), hR.rna]
    · rw [N.reg, hreg _ (by simp [RNN, T1]) (by simp [RNN, T2]), hR.rnn]
    · intro z hz
      rw [N.mem, Function.update_of_ne (by have := addrA_neg j (s.loc a).toNat; omega), hmem]
      exact hR.raw z hz
    · intro j' i' h1 h2
      rw [N.mem, hmem]
      show _ = Function.update s.arr j (Function.update (s.arr j) (s.loc a).toNat (s.loc b)) j' i'
      by_cases e : addrA j' i' = addrA j (s.loc a).toNat
      · obtain ⟨rfl, rfl⟩ := addrA_inj (by simp [NA] at h2; omega) hj16 e
        simp
      · rw [Function.update_of_ne e]
        by_cases h3 : j' = j
        · subst h3
          rw [Function.update_self, Function.update_of_ne (fun h => e (by rw [h]))]
          exact hR.arr _ i' h1 h2
        · rw [Function.update_of_ne h3]; exact hR.arr j' i' h1 h2
    · intro j' i' h1 h2
      show bl (Function.update s.arr j (Function.update (s.arr j) (s.loc a).toNat (s.loc b)) j' i')
        ≤ W + 1
      by_cases h3 : j' = j
      · subst h3; rw [Function.update_self]
        by_cases h4 : i' = (s.loc a).toNat
        · subst h4; rw [Function.update_self]; exact hR.locb b hb
        · rw [Function.update_of_ne h4]; exact hR.arrb _ _ h1 h2
      · rw [Function.update_of_ne h3]; exact hR.arrb _ _ h1 h2
  · rw [N.time]
    have b1 : bl (addrA j (s.loc a).toNat) ≤ W + 6 := by
      have := bl_addr_le (W := W) hj16 h0 (hR.locb a ha)
      convert this using 2; unfold addrA; omega
    have e := le_cI (W := W) (B := B) (1 + bl (addrA j (s.loc a).toNat) + bl (s.loc b))
      (by have := hR.locb b hb; omega)
    have : 4 * cI W B ≤ G W B := by unfold G; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · intro k _
    rw [N.mem, Function.update_of_ne (addrS_ne_addrA k j _ hj1 hj16), hmem]
theorem sum_bl_le (b0 : ℤ) (hb0 : 0 ≤ b0) (hbl : bl b0 ≤ W + 1) (n : ℕ) (hn : n ≤ W)
    (M : ℤ → ℤ) (hM : ∀ z, 0 ≤ z → bl (M z) ≤ W + 1) :
    ∑ j ∈ Finset.range n, (bl (b0 + j) + bl (M (b0 + j))) ≤ n * (2 * W + 3) := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun j : ℕ => bl (b0 + j) + bl (M (b0 + j)))
    (2 * W + 3) (by
      intro j hj
      simp only [Finset.mem_range] at hj
      have h1 : bl (b0 + j) ≤ W + 2 := by
        rw [bl_le_iff] at hbl ⊢
        have : W < 2 ^ (W + 1) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [pow_succ 2 (W + 1)]; omega
      have h2 := hM (b0 + j) (by omega)
      omega)
  simpa using h
theorem query_aux (w x y : ℕ) (hx : x ≤ w + 1) (hy : y ≤ w + 1) :
    1 + x + y + w * (2 * w + 3) ≤ (3 * w + 37) ^ 2 := by nlinarith
theorem bl_queryVal (Φ : CSP) (s : St) (c b : ℕ) : bl (queryVal Φ s c b) ≤ 1 := by
  unfold queryVal; split_ifs <;> decide
theorem case_query {d c b : ℕ} (hd : d < NL) (hc : c < NL) (hb : b < NL) (h0 : 0 ≤ s.loc b)
    (hscope : ∀ c, (Φ.scope c).card ≤ W)
    (hcode : CodeAt P off [.query d c b]) (hR : Rel W s σ) (hpc : σ.pc = off) :
    Post Φ P W B s { (s.setLoc d (queryVal Φ s c b)).tick with oracle := s.oracle + 1 } σ
      (off + 1) := by
  obtain ⟨v, dt, N, hv, hdt⟩ := nxt_query (Φ := Φ) hR.out (codeAt1 hcode hpc)
  have hfun : (fun j : ℕ => σ.mem (σ.reg b + j)) = fun j : ℕ => s.raw (s.loc b + j) := by
    funext j; rw [hR.loc b hb]; exact hR.raw _ (by omega)
  have hv' : v = queryVal Φ s c b := by
    rw [hv, hfun]; unfold queryVal; rw [hR.loc c hc]
  refine post_one (Steps.one σ) (by rw [N.pc, hpc]) ?_ (by rw [N.oracle]; simp; omega)
    ?_ (by simp [St.tick, St.setLoc]) (fun k _ => by rw [N.mem])
  · have := hR.setLoc' hd (v := queryVal Φ s c b) (by have := bl_queryVal Φ s c b; omega) N.out
      (fun r _ _ => by rw [N.reg, hv']) N.mem
    exact this.congr rfl rfl rfl rfl
  · rw [N.time]
    have hsum : (if hc : 0 ≤ σ.reg c ∧ (σ.reg c).toNat < Φ.m then
          ∑ j ∈ Finset.range (Φ.scope ⟨(σ.reg c).toNat, hc.2⟩).card,
            (bl (σ.reg b + j) + bl (σ.mem (σ.reg b + j))) else 0) ≤ W * (2 * W + 3) := by
      split_ifs with hcc
      · refine le_trans (sum_bl_le (σ.reg b) (by rw [hR.loc b hb]; exact h0)
          (by rw [hR.loc b hb]; exact hR.locb b hb) _ (hscope _) σ.mem ?_) ?_
        · intro z hz; rw [hR.raw z hz]; exact hR.rawb z hz
        · exact Nat.mul_le_mul_right _ (hscope _)
      · exact Nat.zero_le _
    have b1 : bl (σ.reg c) ≤ W + 1 := by rw [hR.loc c hc]; exact hR.locb c hc
    have b2 : bl (σ.reg b) ≤ W + 1 := by rw [hR.loc b hb]; exact hR.locb b hb
    have hq : 1 + bl (σ.reg c) + bl (σ.reg b) + W * (2 * W + 3) ≤ cI W B := by
      unfold cI
      have e1 := query_aux W _ _ b1 b2
      exact le_trans e1 (Nat.pow_le_pow_left (by omega) 2)
    have := (cI_le_G (W := W) (B := B))
    omega
end cases
end Cmp
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
variable (Φ : CSP) (P : Program) (W B : ℕ) (ps : ℕ → ℕ)
def Post' (c : ℕ) (s s' : St) (σ : State) (pc : ℕ) : Prop :=
  ∃ σ', Steps Φ P σ σ' ∧ σ'.pc = pc ∧ Rel W s' σ' ∧ σ'.oracle + s.oracle = σ.oracle + s'.oracle ∧
    σ'.time + G W B * s.ops ≤ σ.time + c + G W B * s'.ops ∧ SP (s.depth * (NL + 1)) σ σ'
def SimOK (S : Stmt) (s s' : St) : Prop :=
  ∀ off σ, CodeAt P off (comp ps S off) → off + len S < B → Rel W s σ → σ.pc = off →
    Post Φ P W B s s' σ (off + len S)
variable {Φ P W B ps}
theorem CodeAt.get {pos : ℕ} {code : List Instr} (h : CodeAt P pos code) (i : ℕ)
    (hi : i < code.length) (q : ℕ) (hq : q = pos + i) : P[q]? = some code[i] := by
  subst hq; exact h i hi
theorem CodeAt.cast {p q : ℕ} {code : List Instr} (h : CodeAt P p code) (e : p = q) :
    CodeAt P q code := e ▸ h
section toolkit
variable {s s' s₁ s₂ : St} {σ : State} {pc : ℕ}
theorem Post.post' (h : Post Φ P W B s s' σ pc) : Post' Φ P W B 0 s s' σ pc := by
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨σ', h1, h2, h3, h4, by omega, h6⟩
theorem Post'.tick {c : ℕ} {s' : St} (h : Post' Φ P W B c s s' σ pc) (hc : c ≤ G W B) :
    Post Φ P W B s s'.tick σ pc := by
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨σ', h1, h2, h3.tick, by simpa [St.tick] using h4, ?_, h6⟩
  show σ'.time + G W B * s.ops ≤ σ.time + G W B * (s'.ops + 1)
  rw [Nat.mul_add]; omega
theorem Post'.trans {c1 c2 pc1 : ℕ} (h1 : Post' Φ P W B c1 s s₁ σ pc1)
    (hd : s₁.depth = s.depth)
    (h2 : ∀ τ : State, τ.pc = pc1 → Rel W s₁ τ → Post' Φ P W B c2 s₁ s₂ τ pc) :
    Post' Φ P W B (c1 + c2) s s₂ σ pc := by
  obtain ⟨σ1, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨σ2, b1, b2, b3, b4, b5, b6⟩ := h2 σ1 a2 a3
  refine ⟨σ2, a1.trans b1, b2, b3, by omega, by omega, ?_⟩
  intro k hk; rw [b6 k (by rw [hd]; exact hk), a6 k hk]
theorem Rel.same {s : St} {σ τ : State} (hR : Rel W s σ) (hout : τ.out = none)
    (hreg : τ.reg = σ.reg) (hmem : τ.mem = σ.mem) : Rel W s τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR
  refine ⟨hout, ?_, h3, ?_, ?_, ?_, ?_, h8, ?_, h10⟩ <;> simp only [hreg, hmem] <;> assumption
theorem Post'.pre {c dt t : ℕ} {τ : State} (hR : Rel W s σ) (hst : Steps Φ P σ τ)
    (hout : τ.out = none) (hpc : τ.pc = t) (hreg : τ.reg = σ.reg) (hmem : τ.mem = σ.mem)
    (hor : τ.oracle = σ.oracle) (ht : τ.time = σ.time + dt)
    (h : ∀ τ' : State, τ'.pc = t → Rel W s τ' → Post' Φ P W B c s s' τ' pc) :
    Post' Φ P W B (dt + c) s s' σ pc := by
  obtain ⟨σ2, b1, b2, b3, b4, b5, b6⟩ := h τ hpc (hR.same hout hreg hmem)
  refine ⟨σ2, hst.trans b1, b2, b3, by omega, by omega, ?_⟩
  intro k hk; rw [b6 k hk, hmem]
theorem Post'.jmp {c t : ℕ} (hR : Rel W s σ) (hp : P[σ.pc]? = some (.jmp t))
    (h : ∀ τ' : State, τ'.pc = t → Rel W s τ' → Post' Φ P W B c s s' τ' pc) :
    Post' Φ P W B (1 + c) s s' σ pc := by
  have N := nxt_jmp (Φ := Φ) hR.out hp
  exact Post'.pre hR (Steps.one σ) N.out N.pc N.reg N.mem (by rw [N.oracle]; simp) N.time h
theorem Post'.done {s : St} {σ : State} (hR : Rel W s σ) (hpc : σ.pc = pc) :
    Post' Φ P W B 0 s s σ pc :=
  ⟨σ, Steps.refl σ, hpc, hR, rfl, by omega, fun _ _ => rfl⟩
theorem jlt_cost {s : St} {a b : ℕ} (hR : Rel W s σ) (ha : a < NL) (hb : b < NL) :
    1 + bl (σ.reg a) + bl (σ.reg b) ≤ 2 * W + 3 := by
  rw [hR.loc a ha, hR.loc b hb]; have := hR.locb a ha; have := hR.locb b hb; omega
theorem small_le_G (x : ℕ) (hx : x ≤ 2 * W + 5) : x ≤ G W B :=
  le_trans (le_cI x (by omega)) cI_le_G
end toolkit
section cases
variable {s s₁ s₂ s₃ : St}
theorem case_skip (s : St) : SimOK Φ P W B ps .skip s s := by
  intro off σ _ _ hR hpc
  exact ⟨σ, Steps.refl σ, by simp [len, hpc], hR, rfl, le_rfl, fun _ _ => rfl⟩
theorem case_seq {S T : Stmt} (hS : SimOK Φ P W B ps S s₁ s₂) (hT : SimOK Φ P W B ps T s₂ s₃)
    (hd : s₂.depth = s₁.depth) : SimOK Φ P W B ps (.seq S T) s₁ s₃ := by
  intro off σ hc hB hR hpc
  rw [comp, CodeAt.append, comp_length] at hc
  have h := (Post'.trans (c1 := 0) (c2 := 0) (hS off σ hc.1 (by simp [len] at hB; omega) hR hpc).post'
    hd (fun τ hτ hR' => (hT (off + len S) τ hc.2 (by simp [len] at hB; omega) hR' hτ).post'))
  obtain ⟨σ', a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨σ', a1, by rw [a2]; simp [len]; ring, a3, a4, by omega, a6⟩
theorem case_ite {a b : ℕ} {S T : Stmt} (ha : a < NL) (hb : b < NL) (s' : St)
    (hd : s'.depth = s.depth)
    (hS : s.loc a < s.loc b → SimOK Φ P W B ps S s s') (hT : ¬ s.loc a < s.loc b → SimOK Φ P W B ps T s s') :
    SimOK Φ P W B ps (.ite a b S T) s s'.tick := by
  intro off σ hc hB hR hpc
  have hc2 : CodeAt P off ((([.jlt a b (off + 2), .jmp (off + 3 + len S)] ++ comp ps S (off + 2)) ++
      [.jmp (off + 3 + len S + len T)]) ++ comp ps T (off + 3 + len S)) := hc
  rw [CodeAt.append, CodeAt.append, CodeAt.append] at hc2
  obtain ⟨⟨⟨c1, c3⟩, c4⟩, c5⟩ := hc2
  simp only [List.length_append, List.length_cons, List.length_nil, comp_length] at c3 c4 c5
  have p0 : P[σ.pc]? = some (.jlt a b (off + 2)) := c1.get 0 (by simp) _ (by omega)
  have p1 : P[off + 1]? = some (.jmp (off + 3 + len S)) := c1.get 1 (by simp) _ (by omega)
  have p2 : P[off + 2 + len S]? = some (.jmp (off + 3 + len S + len T)) :=
    c4.get 0 (by simp) _ (by omega)
  have N := nxt_jlt (Φ := Φ) hR.out p0
  have hjc := jlt_cost hR ha hb
  have e : off + len (.ite a b S T) = off + 3 + len S + len T := by simp only [len]; ring
  rw [e]
  simp only [len] at hB
  by_cases h : s.loc a < s.loc b
  · have hl : σ.reg a < σ.reg b := by rw [hR.loc a ha, hR.loc b hb]; exact h
    rw [if_pos hl] at N
    have H : Post' Φ P W B ((1 + bl (σ.reg a) + bl (σ.reg b)) + (0 + (1 + 0))) s s' σ
        (off + 3 + len S + len T) := by
      refine Post'.pre hR (Steps.one σ) N.out N.pc N.reg N.mem (by rw [N.oracle]; simp) N.time ?_
      intro τ hτ hRτ
      refine Post'.trans (hS h (off + 2) τ (c3.cast (by omega)) (by omega) hRτ hτ).post' hd ?_
      intro τ2 hτ2 hR2
      refine Post'.jmp hR2 (by rw [hτ2]; exact p2) ?_
      intro τ3 hτ3 hR3
      exact Post'.done hR3 hτ3
    exact H.tick (small_le_G _ (by omega))
  · have hl : ¬ σ.reg a < σ.reg b := by rw [hR.loc a ha, hR.loc b hb]; exact h
    rw [if_neg hl] at N
    have H : Post' Φ P W B ((1 + bl (σ.reg a) + bl (σ.reg b)) + (1 + 0)) s s' σ
        (off + 3 + len S + len T) := by
      refine Post'.pre hR (Steps.one σ) N.out N.pc N.reg N.mem (by rw [N.oracle]; simp) N.time ?_
      intro τ hτ hRτ
      refine Post'.jmp hRτ (by rw [hτ, hpc]; exact p1) ?_
      intro τ2 hτ2 hR2
      have c5' : CodeAt P (off + 3 + len S) (comp ps T (off + 3 + len S)) := c5.cast (by omega)
      have := (hT h (off + 3 + len S) τ2 c5' (by omega) hR2 hτ2).post'
      simpa [Nat.add_assoc] using this
    exact H.tick (small_le_G _ (by omega))
theorem case_loopT {a b : ℕ} {S : Stmt} (ha : a < NL) (hb : b < NL) (h : s.loc a < s.loc b)
    (hS : SimOK Φ P W B ps S s s₁) (hL : SimOK Φ P W B ps (.loop a b S) s₁ s₂)
    (hd : s₁.depth = s.depth) :
    SimOK Φ P W B ps (.loop a b S) s s₂.tick := by
  intro off σ hc hB hR hpc
  have hc' := hc
  have hc2 : CodeAt P off (([.jlt a b (off + 2), .jmp (off + 3 + len S)] ++ comp ps S (off + 2)) ++
      [.jmp off]) := hc
  rw [CodeAt.append, CodeAt.append] at hc2
  obtain ⟨⟨c1, c3⟩, c4⟩ := hc2
  simp only [List.length_append, List.length_cons, List.length_nil, comp_length] at c3 c4
  have p0 : P[σ.pc]? = some (.jlt a b (off + 2)) := c1.get 0 (by simp) _ (by omega)
  have p2 : P[off + 2 + len S]? = some (.jmp off) := c4.get 0 (by simp) _ (by omega)
  have N := nxt_jlt (Φ := Φ) hR.out p0
  have hjc := jlt_cost hR ha hb
  have hl : σ.reg a < σ.reg b := by rw [hR.loc a ha, hR.loc b hb]; exact h
  rw [if_pos hl] at N
  have H : Post' Φ P W B ((1 + bl (σ.reg a) + bl (σ.reg b)) + (0 + (1 + 0))) s s₂ σ
      (off + len (.loop a b S)) := by
    refine Post'.pre hR (Steps.one σ) N.out N.pc N.reg N.mem (by rw [N.oracle]; simp) N.time ?_
    intro τ hτ hRτ
    refine Post'.trans (hS (off + 2) τ (c3.cast (by omega)) (by simp [len] at hB; omega) hRτ hτ).post'
      hd ?_
    intro τ2 hτ2 hR2
    refine Post'.jmp hR2 (by rw [hτ2]; exact p2) ?_
    intro τ3 hτ3 hR3
    exact (hL off τ3 hc' hB hR3 hτ3).post'
  exact H.tick (small_le_G _ (by omega))
theorem case_loopF {a b : ℕ} {S : Stmt} (ha : a < NL) (hb : b < NL) (h : ¬ s.loc a < s.loc b) :
    SimOK Φ P W B ps (.loop a b S) s s.tick := by
  intro off σ hc hB hR hpc
  have hc2 : CodeAt P off (([.jlt a b (off + 2), .jmp (off + 3 + len S)] ++ comp ps S (off + 2)) ++
      [.jmp off]) := hc
  rw [CodeAt.append, CodeAt.append] at hc2
  obtain ⟨⟨c1, c3⟩, c4⟩ := hc2
  simp only [List.length_append, List.length_cons, List.length_nil, comp_length] at c3 c4
  have p0 : P[σ.pc]? = some (.jlt a b (off + 2)) := c1.get 0 (by simp) _ (by omega)
  have p1 : P[off + 1]? = some (.jmp (off + 3 + len S)) := c1.get 1 (by simp) _ (by omega)
  have N := nxt_jlt (Φ := Φ) hR.out p0
  have hjc := jlt_cost hR ha hb
  have hl : ¬ σ.reg a < σ.reg b := by rw [hR.loc a ha, hR.loc b hb]; exact h
  rw [if_neg hl] at N
  have H : Post' Φ P W B ((1 + bl (σ.reg a) + bl (σ.reg b)) + (1 + 0)) s s σ
      (off + len (.loop a b S)) := by
    refine Post'.pre hR (Steps.one σ) N.out N.pc N.reg N.mem (by rw [N.oracle]; simp) N.time ?_
    intro τ hτ hRτ
    refine Post'.jmp hRτ (by rw [hτ, hpc]; exact p1) ?_
    intro τ2 hτ2 hR2
    exact Post'.done hR2 (by rw [hτ2]; simp [len]; ring)
  exact H.tick (small_le_G _ (by omega))
end cases
end Cmp
end CountingLLL.DetCount.HL
end


