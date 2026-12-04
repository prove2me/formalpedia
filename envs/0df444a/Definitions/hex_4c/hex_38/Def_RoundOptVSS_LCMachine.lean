-- Prove2me | Definitions.hex_4c.hex_38.Def_RoundOptVSS_LCMachine
-- name    : RoundOptVSS_LCMachine
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T12:00:04.57479+00:00
-- url     : https://prove2.me/theorems/4c38f063-80ed-52ac-a6c0-2ecc64bc2cbd
-- title:
--   A verified block layer, parser and subroutine simulator for the RoundOptVSS algebraic RAM
-- statement:
--   Support code for the local-computation clause of Theorem 8.7 (Liu-Zhang and Masserova, STOC 2027 submission 1405): programs over the instruction set of `RoundOptVSS.Supplement.Cost`, with their run lemmas. It contains relocatable program blocks and a step-counting run judgement, parsing and serialisation of the prefix code of machine values, and a simulator that runs a given program as a subroutine in interleaved registers, with a journal of the addresses written, together with the first parts of the program for Protocol 9. Everything is in the namespace `RoundOptVSS.Supplement.DevLC`.
-- source:
--   Liu-Zhang, Masserova, Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity, manuscript (STOC 2027 submission 1405), Theorem 8.7 (support code for local computation), p. 30, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1405.pdf

import Mathlib
import Definitions.hex_46.hex_ed.Def_RoundOptVSS_Model
import Definitions.hex_8a.hex_de.Def_RoundOptVSS_Recovery
import Definitions.hex_17.hex_2d.Def_RoundOptVSS_Supplement_Cost
import Definitions.hex_7c.hex_db.Def_RoundOptVSS_Supplement_KeyUniform
import Definitions.hex_36.hex_79.Def_RoundOptVSS_Supplement_Compiler


section
/-!
# Local computation of Protocol 9 on the algebraic RAM (Theorem 8.7)

## Design

* Registers are split by residue mod 4: `4v` named variables, `4k+1` the simulated machine of a
  subroutine, `4x+2` the heap, `4j+3` the journal.
* The initial input (registers `0, 1, …`) is first moved to heap indices `8, 9, …`.
* No tables: every access to a piece of the input re-scans the prefix code from a saved start.
* A subroutine call writes the input into the simulated registers, runs a constant-size block per
  simulated instruction (each write is journalled), copies the result out, and zeroes the journal
  and the input.
* All control flow of Protocol 9 is fixed-count loops (`protocol9Assign` is an iterate).

This file: blocks, the run judgement, `if` and `while`, and the four-region view of the memory.
-/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Memory, blocks, runs -/

structure Mem (𝔼 : Type) where
  fr : ℕ → 𝔼
  ir : ℕ → ℤ

def Mem.st (m : Mem 𝔼) (pc : ℕ) : MState 𝔼 := ⟨pc, m.fr, m.ir⟩

structure Blk where
  len : ℕ
  code : ℕ → List Instr
  hlen : ∀ b, (code b).length = len

def Has (prog : Program) (base : ℕ) (cd : List Instr) : Prop :=
  ∀ k, k < cd.length → prog[base + k]? = cd[k]?

theorem Has.append {prog : Program} {base : ℕ} {c d : List Instr}
    (h : Has prog base (c ++ d)) : Has prog base c ∧ Has prog (base + c.length) d := by
  constructor
  · intro k hk
    rw [h k (by simp; omega), List.getElem?_append_left hk]
  · intro k hk
    rw [Nat.add_assoc, h (c.length + k) (by simp; omega),
      List.getElem?_append_right (by omega)]
    congr 1
    omega

theorem Has.head {prog : Program} {base : ℕ} {i : Instr} {c : List Instr}
    (h : Has prog base (i :: c)) : prog[base]? = some i := by
  have := h 0 (by simp)
  simpa using this

theorem Has.tail {prog : Program} {base : ℕ} {i : Instr} {c : List Instr}
    (h : Has prog base (i :: c)) : Has prog (base + 1) c :=
  (Has.append (c := [i]) h).2

/-! ## Reachability -/

variable (𝔽) in
def Reach (prog : Program) (s s' : MState 𝔼) (k : ℕ) : Prop :=
  ∃ t ≤ k, mrun 𝔽 prog t s = s'

theorem mrun_halt (prog : Program) (s : MState 𝔼) (h : (s.instr prog).isHalt = true) (t : ℕ) :
    mrun 𝔽 prog t s = s := by
  cases t with
  | zero => rfl
  | succ t => rw [mrun, if_pos h]

theorem mrun_add (prog : Program) (a b : ℕ) (s : MState 𝔼) :
    mrun 𝔽 prog (a + b) s = mrun 𝔽 prog b (mrun 𝔽 prog a s) := by
  induction a generalizing s with
  | zero => simp [mrun]
  | succ a ih =>
    rw [Nat.succ_add]
    by_cases h : (s.instr prog).isHalt = true
    · rw [mrun_halt prog s h, mrun_halt prog s h, mrun_halt prog s h]
    · rw [mrun, if_neg h, ih]
      conv_rhs => rw [mrun, if_neg h]

theorem Reach.refl (prog : Program) (s : MState 𝔼) (k : ℕ) : Reach 𝔽 prog s s k :=
  ⟨0, Nat.zero_le _, rfl⟩

theorem Reach.trans {prog : Program} {s s' s'' : MState 𝔼} {a b : ℕ}
    (h : Reach 𝔽 prog s s' a) (h' : Reach 𝔽 prog s' s'' b) : Reach 𝔽 prog s s'' (a + b) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact ⟨t + u, by omega, mrun_add _ _ _ _⟩

theorem Reach.mono {prog : Program} {s s' : MState 𝔼} {a b : ℕ}
    (h : Reach 𝔽 prog s s' a) (hab : a ≤ b) : Reach 𝔽 prog s s' b := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, by omega, e⟩

theorem Reach.one {prog : Program} {s : MState 𝔼} {i : Instr} (hi : prog[s.pc]? = some i)
    (hh : i.isHalt = false) : Reach 𝔽 prog s (mstep 𝔽 prog s) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  have : s.instr prog = i := by
    rw [MState.instr, List.getD_eq_getElem?_getD, hi]; rfl
  rw [mrun, if_neg (by rw [this, hh]; simp), mrun]

theorem instr_of {prog : Program} {s : MState 𝔼} {i : Instr} (hi : prog[s.pc]? = some i) :
    s.instr prog = i := by
  rw [MState.instr, List.getD_eq_getElem?_getD, hi]; rfl

/-! ## The run judgement -/

variable (𝔽) in
def Run (b : Blk) (m : Mem 𝔼) (k : ℕ) (Q : Mem 𝔼 → Prop) : Prop :=
  ∀ (prog : Program) (base : ℕ), Has prog base (b.code base) →
    ∃ m' : Mem 𝔼, Reach 𝔽 prog (m.st base) (m'.st (base + b.len)) k ∧ Q m'

theorem Run.mono {b : Blk} {m : Mem 𝔼} {k k' : ℕ} {Q Q' : Mem 𝔼 → Prop}
    (h : Run 𝔽 b m k Q) (hk : k ≤ k') (hQ : ∀ m', Q m' → Q' m') : Run 𝔽 b m k' Q' := by
  intro prog base hh
  obtain ⟨m', r, q⟩ := h prog base hh
  exact ⟨m', r.mono hk, hQ _ q⟩

def Blk.seq (a b : Blk) : Blk where
  len := a.len + b.len
  code p := a.code p ++ b.code (p + a.len)
  hlen p := by simp [a.hlen, b.hlen]

def Blk.skip : Blk := ⟨0, fun _ => [], fun _ => rfl⟩

def Blk.op (i : Instr) : Blk := ⟨1, fun _ => [i], fun _ => rfl⟩

infixr:60 " ;; " => Blk.seq

theorem run_seq {a b : Blk} {m : Mem 𝔼} {k1 k2 : ℕ} {Q1 Q : Mem 𝔼 → Prop}
    (h1 : Run 𝔽 a m k1 Q1) (h2 : ∀ m', Q1 m' → Run 𝔽 b m' k2 Q) :
    Run 𝔽 (a ;; b) m (k1 + k2) Q := by
  intro prog base hh
  obtain ⟨ha, hb⟩ := Has.append hh
  rw [a.hlen] at hb
  obtain ⟨m1, r1, q1⟩ := h1 prog base ha
  obtain ⟨m2, r2, q2⟩ := h2 m1 q1 prog (base + a.len) hb
  refine ⟨m2, ?_, q2⟩
  have : base + (a ;; b).len = base + a.len + b.len := by simp [Blk.seq]; omega
  rw [this]
  exact r1.trans r2

theorem run_skip {m : Mem 𝔼} {k : ℕ} {Q : Mem 𝔼 → Prop} (h : Q m) : Run 𝔽 Blk.skip m k Q :=
  fun _ _ _ => ⟨m, Reach.refl _ _ _, h⟩

/-! ## Straight instructions -/

open Classical in
noncomputable def eff (i : Instr) (m : Mem 𝔼) : Mem 𝔼 :=
  match i with
  | .fadd i j k => ⟨Function.update m.fr i (m.fr j + m.fr k), m.ir⟩
  | .fsub i j k => ⟨Function.update m.fr i (m.fr j - m.fr k), m.ir⟩
  | .fmul i j k => ⟨Function.update m.fr i (m.fr j * m.fr k), m.ir⟩
  | .finv i j => ⟨Function.update m.fr i (m.fr j)⁻¹, m.ir⟩
  | .fzero i => ⟨Function.update m.fr i 0, m.ir⟩
  | .fone i => ⟨Function.update m.fr i 1, m.ir⟩
  | .fcopy i j => ⟨Function.update m.fr i (m.fr j), m.ir⟩
  | .fload i j => ⟨Function.update m.fr i (m.fr (m.ir j).toNat), m.ir⟩
  | .fstore i j => ⟨Function.update m.fr (m.ir i).toNat (m.fr j), m.ir⟩
  | .iconst i c => ⟨m.fr, Function.update m.ir i c⟩
  | .iadd i j k => ⟨m.fr, Function.update m.ir i (m.ir j + m.ir k)⟩
  | .isub i j k => ⟨m.fr, Function.update m.ir i (m.ir j - m.ir k)⟩
  | .iload i j => ⟨m.fr, Function.update m.ir i (m.ir (m.ir j).toNat)⟩
  | .istore i j => ⟨m.fr, Function.update m.ir (m.ir i).toNat (m.ir j)⟩
  | _ => m

def straight : Instr → Bool
  | .fbz _ _ => false
  | .fbsub _ _ => false
  | .iblt _ _ _ => false
  | .halt => false
  | _ => true

theorem mstep_straight (prog : Program) (m : Mem 𝔼) (pc : ℕ) (i : Instr)
    (hi : prog[pc]? = some i) (hs : straight i = true) :
    mstep 𝔽 prog (m.st pc) = (eff i m).st (pc + 1) := by
  have h : (m.st pc).instr prog = i := instr_of hi
  unfold mstep
  rw [h]
  cases i <;> first | rfl | (simp [straight] at hs)

theorem reach_straight {prog : Program} {m : Mem 𝔼} {pc : ℕ} {i : Instr}
    (hi : prog[pc]? = some i) (hs : straight i = true) :
    Reach 𝔽 prog (m.st pc) ((eff i m).st (pc + 1)) 1 := by
  rw [← mstep_straight (𝔽 := 𝔽) prog m pc i hi hs]
  refine Reach.one (i := i) hi ?_
  cases i <;> first | rfl | (simp [straight] at hs)

theorem reach_iblt {prog : Program} {m : Mem 𝔼} {pc i j l : ℕ}
    (hi : prog[pc]? = some (.iblt i j l)) :
    Reach 𝔽 prog (m.st pc) (m.st (if m.ir i < m.ir j then l else pc + 1)) 1 := by
  have h : (m.st pc).instr prog = .iblt i j l := instr_of hi
  have : mstep 𝔽 prog (m.st pc) = m.st (if m.ir i < m.ir j then l else pc + 1) := by
    unfold mstep
    rw [h]
    rfl
  rw [← this]
  exact Reach.one (i := .iblt i j l) hi rfl

theorem reach_jlt {prog : Program} {m : Mem 𝔼} {pc i j l : ℕ}
    (hi : prog[pc]? = some (.iblt i j l)) (h : m.ir i < m.ir j) :
    Reach 𝔽 prog (m.st pc) (m.st l) 1 := by
  have := reach_iblt (𝔽 := 𝔽) (m := m) hi
  rwa [if_pos h] at this

theorem reach_jge {prog : Program} {m : Mem 𝔼} {pc i j l : ℕ}
    (hi : prog[pc]? = some (.iblt i j l)) (h : ¬ m.ir i < m.ir j) :
    Reach 𝔽 prog (m.st pc) (m.st (pc + 1)) 1 := by
  have := reach_iblt (𝔽 := 𝔽) (m := m) hi
  rwa [if_neg h] at this

theorem run_op {i : Instr} {m : Mem 𝔼} {Q : Mem 𝔼 → Prop} (hs : straight i = true)
    (h : Q (eff i m)) : Run 𝔽 (Blk.op i) m 1 Q := by
  intro prog base hh
  exact ⟨_, reach_straight hh.head hs, h⟩

/-! ## `if` and `while`

`ZO m` : register `0` is smaller than register `4` (the constants `0`, `1`), used to jump. -/

def ZO (m : Mem 𝔼) : Prop := m.ir 0 < m.ir 4

def Blk.ite (i j : ℕ) (a b : Blk) : Blk where
  len := a.len + b.len + 2
  code p := .iblt i j (p + b.len + 2) :: b.code (p + 1) ++
    (.iblt 0 4 (p + (a.len + b.len + 2)) :: a.code (p + b.len + 2))
  hlen p := by simp [a.hlen, b.hlen]; omega

def Blk.loop (i j : ℕ) (b : Blk) : Blk where
  len := b.len + 3
  code p := .iblt i j (p + 2) :: .iblt 0 4 (p + (b.len + 3)) :: b.code (p + 2) ++ [.iblt 0 4 p]
  hlen p := by simp [b.hlen]

theorem run_ite {a b : Blk} {i j : ℕ} {m : Mem 𝔼} {k : ℕ} {Q : Mem 𝔼 → Prop}
    (ht : m.ir i < m.ir j → Run 𝔽 a m k Q)
    (hf : ¬ m.ir i < m.ir j → Run 𝔽 b m k (fun m' => ZO m' ∧ Q m')) :
    Run 𝔽 (Blk.ite i j a b) m (k + 2) Q := by
  intro prog base hh
  simp only [Blk.ite] at hh
  obtain ⟨h1, h2⟩ := Has.append hh
  have h2' : base + (Instr.iblt i j (base + b.len + 2) :: b.code (base + 1)).length
      = base + b.len + 1 := by simp [b.hlen]; omega
  rw [h2'] at h2
  have hb : Has prog (base + 1) (b.code (base + 1)) := h1.tail
  have ha : Has prog (base + b.len + 2) (a.code (base + b.len + 2)) := h2.tail
  have hlen : base + (Blk.ite i j a b).len = base + b.len + 2 + a.len := by
    simp [Blk.ite]; omega
  by_cases hc : m.ir i < m.ir j
  · obtain ⟨m', r, q⟩ := ht hc prog _ ha
    refine ⟨m', ?_, q⟩
    rw [hlen]
    exact ((reach_jlt h1.head hc).trans r).mono (by omega)
  · obtain ⟨m', r, z, q⟩ := hf hc prog _ hb
    refine ⟨m', ?_, q⟩
    have j1 : prog[base + 1 + b.len]? = some (.iblt 0 4 (base + (a.len + b.len + 2))) := by
      have := h2.head
      rwa [show base + b.len + 1 = base + 1 + b.len by omega] at this
    have e : base + (a.len + b.len + 2) = base + (Blk.ite i j a b).len := rfl
    rw [← e]
    exact (((reach_jge h1.head hc).trans r).trans (reach_jlt j1 z)).mono (by omega)

theorem run_loop_exit {b : Blk} {i j : ℕ} {m : Mem 𝔼} {k : ℕ} {Q : Mem 𝔼 → Prop}
    (hc : ¬ m.ir i < m.ir j) (hz : ZO m) (hq : Q m) (hk : 2 ≤ k) :
    Run 𝔽 (Blk.loop i j b) m k Q := by
  intro prog base hh
  simp only [Blk.loop] at hh
  refine ⟨m, ?_, hq⟩
  have h0 := hh.head
  have h1 := hh.tail.head
  exact ((reach_jge h0 hc).trans (reach_jlt h1 hz)).mono hk

theorem run_loop_step {b : Blk} {i j : ℕ} {m : Mem 𝔼} {k1 k2 k : ℕ} {Q : Mem 𝔼 → Prop}
    (hc : m.ir i < m.ir j)
    (hb : Run 𝔽 b m k1 (fun m' => ZO m' ∧ Run 𝔽 (Blk.loop i j b) m' k2 Q))
    (hk : k1 + k2 + 2 ≤ k) : Run 𝔽 (Blk.loop i j b) m k Q := by
  intro prog base hh
  have hh' := hh
  simp only [Blk.loop] at hh
  have h0 := hh.head
  obtain ⟨h1, h2⟩ := Has.append hh
  have hbody : Has prog (base + 2) (b.code (base + 2)) := h1.tail.tail
  obtain ⟨m1, r1, z, hl⟩ := hb prog _ hbody
  obtain ⟨m2, r2, q⟩ := hl prog base hh'
  refine ⟨m2, ?_, q⟩
  have j1 : prog[base + 2 + b.len]? = some (.iblt 0 4 base) := by
    have := h2.head
    simp only [List.length_cons, b.hlen] at this
    rwa [show base + (b.len + 1 + 1) = base + 2 + b.len by omega] at this
  exact ((((reach_jlt h0 hc).trans r1).trans (reach_jlt j1 z)).trans r2).mono (by omega)

/-- Loop with a known number of iterations. -/
theorem run_loop_count {b : Blk} {i j : ℕ} {m : Mem 𝔼} {c : ℕ} (N : ℕ)
    (I : ℕ → Mem 𝔼 → Prop) (h0 : I 0 m)
    (hstep : ∀ t < N, ∀ m, I t m → m.ir i < m.ir j ∧ Run 𝔽 b m c (I (t + 1)))
    (hz : ∀ t ≤ N, ∀ m, I t m → ZO m)
    (hexit : ∀ m, I N m → ¬ m.ir i < m.ir j) :
    Run 𝔽 (Blk.loop i j b) m (N * (c + 2) + 2) (I N) := by
  suffices H : ∀ d t, t + d = N → ∀ m, I t m →
      Run 𝔽 (Blk.loop i j b) m (d * (c + 2) + 2) (I N) from H N 0 (by omega) m h0
  intro d
  induction d with
  | zero =>
    intro t ht m hm
    have : t = N := by omega
    subst this
    exact run_loop_exit (hexit m hm) (hz _ le_rfl m hm) hm (by omega)
  | succ d ih =>
    intro t ht m hm
    obtain ⟨hc, hr⟩ := hstep t (by omega) m hm
    refine run_loop_step (k1 := c) (k2 := d * (c + 2) + 2) hc ?_ (le_of_eq (by ring))
    exact hr.mono le_rfl fun m' hm' =>
      ⟨hz (t + 1) (by omega) m' hm', ih (t + 1) (by omega) m' hm'⟩

/-! ## The four regions -/

structure A (𝔼 : Type) where
  v : ℕ → ℤ
  s : ℕ → ℤ
  h : ℕ → ℤ
  j : ℕ → ℤ
  fv : ℕ → 𝔼
  fs : ℕ → 𝔼
  fh : ℕ → 𝔼
  fx : ℕ → 𝔼

def weave {α : Type} (a b c d : ℕ → α) : ℕ → α := fun n =>
  if n % 4 = 0 then a (n / 4) else if n % 4 = 1 then b (n / 4)
  else if n % 4 = 2 then c (n / 4) else d (n / 4)

section weave
variable {α : Type} (a b c d : ℕ → α) (k : ℕ)

@[simp] theorem weave0 : weave a b c d (4 * k) = a k := by
  simp [weave]
@[simp] theorem weave1 : weave a b c d (4 * k + 1) = b k := by
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 1) / 4 = k := by omega
  simp [weave, h1, h2]
@[simp] theorem weave2 : weave a b c d (4 * k + 2) = c k := by
  have h1 : (4 * k + 2) % 4 = 2 := by omega
  have h2 : (4 * k + 2) / 4 = k := by omega
  simp [weave, h1, h2]
@[simp] theorem weave3 : weave a b c d (4 * k + 3) = d k := by
  have h1 : (4 * k + 3) % 4 = 3 := by omega
  have h2 : (4 * k + 3) / 4 = k := by omega
  simp [weave, h1, h2]

theorem weave_cases (n : ℕ) : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
  ⟨n / 4, by omega⟩

theorem weave_ext {f g : ℕ → α} (h0 : ∀ k, f (4 * k) = g (4 * k))
    (h1 : ∀ k, f (4 * k + 1) = g (4 * k + 1)) (h2 : ∀ k, f (4 * k + 2) = g (4 * k + 2))
    (h3 : ∀ k, f (4 * k + 3) = g (4 * k + 3)) : f = g := by
  funext n
  obtain ⟨k, h | h | h | h⟩ := weave_cases n <;> subst h
  exacts [h0 k, h1 k, h2 k, h3 k]

theorem upd_weave0 (x : α) :
    Function.update (weave a b c d) (4 * k) x = weave (Function.update a k x) b c d := by
  refine weave_ext (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) <;>
    simp only [Function.update_apply, weave0, weave1, weave2, weave3] <;>
    (split_ifs <;> first | rfl | omega)
theorem upd_weave1 (x : α) :
    Function.update (weave a b c d) (4 * k + 1) x = weave a (Function.update b k x) c d := by
  refine weave_ext (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) <;>
    simp only [Function.update_apply, weave0, weave1, weave2, weave3] <;>
    (split_ifs <;> first | rfl | omega)
theorem upd_weave2 (x : α) :
    Function.update (weave a b c d) (4 * k + 2) x = weave a b (Function.update c k x) d := by
  refine weave_ext (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) <;>
    simp only [Function.update_apply, weave0, weave1, weave2, weave3] <;>
    (split_ifs <;> first | rfl | omega)
theorem upd_weave3 (x : α) :
    Function.update (weave a b c d) (4 * k + 3) x = weave a b c (Function.update d k x) := by
  refine weave_ext (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) <;>
    simp only [Function.update_apply, weave0, weave1, weave2, weave3] <;>
    (split_ifs <;> first | rfl | omega)

end weave

def A.enc (a : A 𝔼) : Mem 𝔼 := ⟨weave a.fv a.fs a.fh a.fx, weave a.v a.s a.h a.j⟩

/-- Assign variable `d`. -/
abbrev A.setv (a : A 𝔼) (d : ℕ) (z : ℤ) : A 𝔼 := { a with v := Function.update a.v d z }
abbrev A.setfv (a : A 𝔼) (d : ℕ) (x : 𝔼) : A 𝔼 := { a with fv := Function.update a.fv d x }

variable (𝔽) in
def RunA (b : Blk) (a : A 𝔼) (k : ℕ) (Q : A 𝔼 → Prop) : Prop :=
  Run 𝔽 b a.enc k (fun m => ∃ a' : A 𝔼, m = a'.enc ∧ Q a')

theorem RunA.mono {b : Blk} {a : A 𝔼} {k k' : ℕ} {Q Q' : A 𝔼 → Prop}
    (h : RunA 𝔽 b a k Q) (hk : k ≤ k') (hQ : ∀ a', Q a' → Q' a') : RunA 𝔽 b a k' Q' :=
  Run.mono h hk fun _ ⟨a', e, q⟩ => ⟨a', e, hQ _ q⟩

theorem seqA {b c : Blk} {a : A 𝔼} {k1 k2 : ℕ} {Q1 Q : A 𝔼 → Prop}
    (h1 : RunA 𝔽 b a k1 Q1) (h2 : ∀ a', Q1 a' → RunA 𝔽 c a' k2 Q) :
    RunA 𝔽 (b ;; c) a (k1 + k2) Q :=
  run_seq h1 fun _ ⟨a', e, q⟩ => e ▸ h2 a' q

theorem seqA' {b c : Blk} {a : A 𝔼} {k1 k2 k : ℕ} {Q1 Q : A 𝔼 → Prop}
    (h1 : RunA 𝔽 b a k1 Q1) (h2 : ∀ a', Q1 a' → RunA 𝔽 c a' k2 Q) (hk : k1 + k2 ≤ k) :
    RunA 𝔽 (b ;; c) a k Q :=
  (seqA h1 h2).mono hk fun _ h => h

theorem skipA {a : A 𝔼} {k : ℕ} {Q : A 𝔼 → Prop} (h : Q a) : RunA 𝔽 Blk.skip a k Q :=
  run_skip ⟨a, rfl, h⟩

/-- One straight instruction followed by the rest. -/
theorem stepA {i : Instr} {c : Blk} {a a' : A 𝔼} {k : ℕ} {Q : A 𝔼 → Prop}
    (hs : straight i = true) (he : eff i a.enc = a'.enc) (h : RunA 𝔽 c a' k Q) :
    RunA 𝔽 (Blk.op i ;; c) a (k + 1) Q := by
  rw [Nat.add_comm]
  exact run_seq (Q1 := fun m => m = a'.enc) (run_op hs he) fun m hm => hm ▸ h

theorem lastA {i : Instr} {a a' : A 𝔼} {Q : A 𝔼 → Prop}
    (hs : straight i = true) (he : eff i a.enc = a'.enc) (h : Q a') :
    RunA 𝔽 (Blk.op i) a 1 Q :=
  run_op hs ⟨a', he, h⟩

/-- Constants: variables `0, 1, 2` hold `0, 1, 4`. -/
structure Cst (a : A 𝔼) : Prop where
  z : a.v 0 = 0
  o : a.v 1 = 1
  f : a.v 2 = 4

theorem Cst.zo {a : A 𝔼} (h : Cst a) : ZO a.enc := by
  have h0 : a.enc.ir 0 = a.v 0 := weave0 a.v a.s a.h a.j 0
  have h1 : a.enc.ir 4 = a.v 1 := weave0 a.v a.s a.h a.j 1
  show a.enc.ir 0 < a.enc.ir 4
  rw [h0, h1, h.z, h.o]
  exact one_pos

@[simp] theorem enc_ir0 (a : A 𝔼) (k : ℕ) : a.enc.ir (4 * k) = a.v k := weave0 _ _ _ _ _

def Blk.ifLt (x y : ℕ) (a b : Blk) : Blk := Blk.ite (4 * x) (4 * y) a b
def Blk.whileLt (x y : ℕ) (b : Blk) : Blk := Blk.loop (4 * x) (4 * y) b

theorem ifA {b c : Blk} {x y : ℕ} {a : A 𝔼} {k : ℕ} {Q : A 𝔼 → Prop}
    (ht : a.v x < a.v y → RunA 𝔽 b a k Q)
    (hf : ¬ a.v x < a.v y → RunA 𝔽 c a k (fun a' => Cst a' ∧ Q a')) :
    RunA 𝔽 (Blk.ifLt x y b c) a (k + 2) Q := by
  refine run_ite (fun h => ht (by simpa only [enc_ir0] using h)) fun h => ?_
  have h' := hf (by simpa only [enc_ir0] using h)
  refine Run.mono h' le_rfl fun m hm => ?_
  obtain ⟨a', e, hc, q⟩ := hm
  exact ⟨e ▸ hc.zo, a', e, q⟩

theorem whileA_exit {b : Blk} {x y : ℕ} {a : A 𝔼} {k : ℕ} {Q : A 𝔼 → Prop}
    (hc : ¬ a.v x < a.v y) (hz : Cst a) (hq : Q a) (hk : 2 ≤ k) :
    RunA 𝔽 (Blk.whileLt x y b) a k Q :=
  run_loop_exit (by simpa using hc) hz.zo ⟨a, rfl, hq⟩ hk

theorem whileA_step {b : Blk} {x y : ℕ} {a : A 𝔼} {k1 k2 k : ℕ} {Q : A 𝔼 → Prop}
    (hc : a.v x < a.v y)
    (hb : RunA 𝔽 b a k1 (fun a' => Cst a' ∧ RunA 𝔽 (Blk.whileLt x y b) a' k2 Q))
    (hk : k1 + k2 + 2 ≤ k) : RunA 𝔽 (Blk.whileLt x y b) a k Q := by
  refine run_loop_step (k1 := k1) (k2 := k2) (by simpa using hc) ?_ hk
  exact Run.mono hb le_rfl fun _ ⟨a', e, hc, q⟩ => ⟨e ▸ hc.zo, e ▸ q⟩

theorem whileA_count {b : Blk} {x y : ℕ} {a : A 𝔼} {c k : ℕ} {Q : A 𝔼 → Prop} (N : ℕ)
    (I : ℕ → A 𝔼 → Prop) (h0 : I 0 a)
    (hstep : ∀ t < N, ∀ a, I t a → a.v x < a.v y ∧ RunA 𝔽 b a c (I (t + 1)))
    (hz : ∀ t ≤ N, ∀ a, I t a → Cst a)
    (hexit : ∀ a, I N a → ¬ a.v x < a.v y)
    (hq : ∀ a, I N a → Q a) (hk : N * (c + 2) + 2 ≤ k) :
    RunA 𝔽 (Blk.whileLt x y b) a k Q := by
  have := run_loop_count (𝔽 := 𝔽) (b := b) (i := 4 * x) (j := 4 * y) (m := a.enc) (c := c) N
    (fun t m => ∃ a' : A 𝔼, m = a'.enc ∧ I t a') ⟨a, rfl, h0⟩
    (fun t ht m ⟨a', e, hI⟩ => by
      subst e
      obtain ⟨h1, h2⟩ := hstep t ht a' hI
      exact ⟨by simpa using h1, h2⟩)
    (fun t ht m ⟨a', e, hI⟩ => e ▸ (hz t ht a' hI).zo)
    (fun m ⟨a', e, hI⟩ => by subst e; simpa using hexit a' hI)
  exact Run.mono this hk fun _ ⟨a', e, hI⟩ => ⟨a', e, hq _ hI⟩

/-! ## Typed instructions -/

section Typed

variable (a : A 𝔼) (d x y p q : ℕ)

def vconst (d : ℕ) (c : ℤ) : Blk := Blk.op (.iconst (4 * d) c)
def vadd (d x y : ℕ) : Blk := Blk.op (.iadd (4 * d) (4 * x) (4 * y))
def vsub (d x y : ℕ) : Blk := Blk.op (.isub (4 * d) (4 * x) (4 * y))
/-- Load an integer through the address in variable `p`. -/
def vload (d p : ℕ) : Blk := Blk.op (.iload (4 * d) (4 * p))
def vstore (p s : ℕ) : Blk := Blk.op (.istore (4 * p) (4 * s))
def floadB (d p : ℕ) : Blk := Blk.op (.fload (4 * d) (4 * p))
def fstoreB (p s : ℕ) : Blk := Blk.op (.fstore (4 * p) (4 * s))
def fsubB (d x y : ℕ) : Blk := Blk.op (.fsub (4 * d) (4 * x) (4 * y))
def fmulB (d x y : ℕ) : Blk := Blk.op (.fmul (4 * d) (4 * x) (4 * y))
def fzeroB (d : ℕ) : Blk := Blk.op (.fzero (4 * d))

theorem e_vconst (c : ℤ) : eff (.iconst (4 * d) c) a.enc = (a.setv d c).enc := by
  simp only [eff, A.enc, upd_weave0]
theorem e_vadd : eff (.iadd (4 * d) (4 * x) (4 * y)) a.enc = (a.setv d (a.v x + a.v y)).enc := by
  simp only [eff, A.enc, upd_weave0, weave0]
theorem e_vsub : eff (.isub (4 * d) (4 * x) (4 * y)) a.enc = (a.setv d (a.v x - a.v y)).enc := by
  simp only [eff, A.enc, upd_weave0, weave0]
theorem e_fsub : eff (.fsub (4 * d) (4 * x) (4 * y)) a.enc
    = (a.setfv d (a.fv x - a.fv y)).enc := by
  simp only [eff, A.enc, upd_weave0, weave0]
theorem e_fmul : eff (.fmul (4 * d) (4 * x) (4 * y)) a.enc
    = (a.setfv d (a.fv x * a.fv y)).enc := by
  simp only [eff, A.enc, upd_weave0, weave0]
theorem e_fzero : eff (.fzero (4 * d) : Instr) a.enc = (a.setfv d 0).enc := by
  simp only [eff, A.enc, upd_weave0]

/-- The address of heap index `k`, simulated register `k`, journal index `k`. -/
def hA (k : ℕ) : ℤ := ((4 * k + 2 : ℕ) : ℤ)
def sA (k : ℕ) : ℤ := ((4 * k + 1 : ℕ) : ℤ)
def jA (k : ℕ) : ℤ := ((4 * k + 3 : ℕ) : ℤ)

@[simp] theorem hA_nat (k : ℕ) : (hA k).toNat = 4 * k + 2 := Int.toNat_natCast _
@[simp] theorem sA_nat (k : ℕ) : (sA k).toNat = 4 * k + 1 := Int.toNat_natCast _
@[simp] theorem jA_nat (k : ℕ) : (jA k).toNat = 4 * k + 3 := Int.toNat_natCast _

theorem hA_succ (k : ℕ) : hA k + 4 = hA (k + 1) := by unfold hA; push_cast; ring
theorem sA_succ (k : ℕ) : sA k + 4 = sA (k + 1) := by unfold sA; push_cast; ring
theorem hA_add (k n : ℕ) : hA (k + n) = hA k + 4 * (n : ℤ) := by unfold hA; push_cast; ring
theorem sA_add (k n : ℕ) : sA (k + n) = sA k + 4 * (n : ℤ) := by unfold sA; push_cast; ring
theorem hA_lt {k l : ℕ} : hA k < hA l ↔ k < l := by unfold hA; omega
theorem sA_lt {k l : ℕ} : sA k < sA l ↔ k < l := by unfold sA; omega
theorem jA_lt {k l : ℕ} : jA k < jA l ↔ k < l := by unfold jA; omega

theorem e_hload {k : ℕ} (hp : a.v p = hA k) :
    eff (.iload (4 * d) (4 * p)) a.enc = (a.setv d (a.h k)).enc := by
  simp only [eff, A.enc, weave0, hp, hA_nat, weave2, upd_weave0]
theorem e_sload {k : ℕ} (hp : a.v p = sA k) :
    eff (.iload (4 * d) (4 * p)) a.enc = (a.setv d (a.s k)).enc := by
  simp only [eff, A.enc, weave0, hp, sA_nat, weave1, upd_weave0]
theorem e_jload {k : ℕ} (hp : a.v p = jA k) :
    eff (.iload (4 * d) (4 * p)) a.enc = (a.setv d (a.j k)).enc := by
  simp only [eff, A.enc, weave0, hp, jA_nat, weave3, upd_weave0]
theorem e_hstore {k : ℕ} (hp : a.v p = hA k) :
    eff (.istore (4 * p) (4 * q)) a.enc = ({ a with h := Function.update a.h k (a.v q) }).enc := by
  simp only [eff, A.enc, weave0, hp, hA_nat, upd_weave2]
theorem e_sstore {k : ℕ} (hp : a.v p = sA k) :
    eff (.istore (4 * p) (4 * q)) a.enc = ({ a with s := Function.update a.s k (a.v q) }).enc := by
  simp only [eff, A.enc, weave0, hp, sA_nat, upd_weave1]
theorem e_jstore {k : ℕ} (hp : a.v p = jA k) :
    eff (.istore (4 * p) (4 * q)) a.enc = ({ a with j := Function.update a.j k (a.v q) }).enc := by
  simp only [eff, A.enc, weave0, hp, jA_nat, upd_weave3]
theorem e_fhload {k : ℕ} (hp : a.v p = hA k) :
    eff (.fload (4 * d) (4 * p)) a.enc = (a.setfv d (a.fh k)).enc := by
  simp only [eff, A.enc, weave0, hp, hA_nat, weave2, upd_weave0]
theorem e_fsload {k : ℕ} (hp : a.v p = sA k) :
    eff (.fload (4 * d) (4 * p)) a.enc = (a.setfv d (a.fs k)).enc := by
  simp only [eff, A.enc, weave0, hp, sA_nat, weave1, upd_weave0]
theorem e_fhstore {k : ℕ} (hp : a.v p = hA k) :
    eff (.fstore (4 * p) (4 * q)) a.enc = ({ a with fh := Function.update a.fh k (a.fv q) }).enc := by
  simp only [eff, A.enc, weave0, hp, hA_nat, upd_weave2]
theorem e_fsstore {k : ℕ} (hp : a.v p = sA k) :
    eff (.fstore (4 * p) (4 * q)) a.enc = ({ a with fs := Function.update a.fs k (a.fv q) }).enc := by
  simp only [eff, A.enc, weave0, hp, sA_nat, upd_weave1]

end Typed

end RoundOptVSS.Supplement.DevLC
end

section
/-!
Parsing and emission primitives. Variables: `0,1,2` constants; `3,4` the cursor (integer and field
pointer); `5..19` scratch of the low-level routines; `20..29` of the list routines; `8,10` the output
cursor in the simulated registers.
-/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Segments -/

def Seg {α : Type} (g : ℕ → α) (x : ℕ) (l : List α) : Prop :=
  ∀ k (hk : k < l.length), g (x + k) = l[k]

theorem seg_nil {α : Type} (g : ℕ → α) (x : ℕ) : Seg g x [] := fun k hk => by simp at hk

theorem seg_cons {α : Type} {g : ℕ → α} {x : ℕ} {c : α} {l : List α} :
    Seg g x (c :: l) ↔ g x = c ∧ Seg g (x + 1) l := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _), fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    rw [show x + 1 + k = x + (k + 1) by omega]
    simpa using this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      rw [show x + (k + 1) = x + 1 + k by omega]
      simpa using h k (by simpa using hk)

theorem seg_append {α : Type} {g : ℕ → α} {x : ℕ} {l m : List α} :
    Seg g x (l ++ m) ↔ Seg g x l ∧ Seg g (x + l.length) m := by
  induction l generalizing x with
  | nil => simp [seg_nil]
  | cons c l ih =>
    simp only [List.cons_append, seg_cons, ih, List.length_cons, and_assoc]
    rw [show x + 1 + l.length = x + (l.length + 1) by omega]

/-- Overwrite a segment. -/
def wr {α : Type} (g : ℕ → α) (d : ℕ) (l : List α) : ℕ → α := fun k =>
  if h : d ≤ k ∧ k - d < l.length then l[k - d]'h.2 else g k

@[simp] theorem wr_nil {α : Type} (g : ℕ → α) (d : ℕ) : wr g d [] = g := by
  funext k; simp [wr]

theorem wr_append {α : Type} (g : ℕ → α) (d : ℕ) (l m : List α) :
    wr (wr g d l) (d + l.length) m = wr g d (l ++ m) := by
  funext k
  unfold wr
  by_cases h1 : d + l.length ≤ k ∧ k - (d + l.length) < m.length
  · have h2 : d ≤ k ∧ k - d < (l ++ m).length := by simp; omega
    rw [dif_pos h1, dif_pos h2, List.getElem_append_right (by omega)]
    congr 1
    omega
  · rw [dif_neg h1]
    by_cases h3 : d ≤ k ∧ k - d < l.length
    · have h2 : d ≤ k ∧ k - d < (l ++ m).length := by simp; omega
      rw [dif_pos h3, dif_pos h2, List.getElem_append_left h3.2]
    · have h2 : ¬ (d ≤ k ∧ k - d < (l ++ m).length) := by simp; omega
      rw [dif_neg h3, dif_neg h2]

theorem wr_one {α : Type} (g : ℕ → α) (d : ℕ) (c : α) :
    Function.update g d c = wr g d [c] := by
  funext k
  unfold wr
  by_cases h : k = d
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg (by simp; omega)]

/-! ## Values in the heap -/

def lz (v : MVal 𝔼) : ℕ := v.ints.length

theorem flds_le_ints (v : MVal 𝔼) : v.flds.length ≤ v.ints.length := by
  induction v with
  | int z => simp [MVal.flds]
  | fld x => simp [MVal.flds, MVal.ints]
  | nil => simp [MVal.flds]
  | cons a b iha ihb => simp [MVal.flds, MVal.ints]; omega

def ValAt (a : A 𝔼) (x y : ℕ) (v : MVal 𝔼) : Prop := Seg a.h x v.ints ∧ Seg a.fh y v.flds

theorem valAt_cons {a : A 𝔼} {x y : ℕ} {u w : MVal 𝔼} :
    ValAt a x y (.cons u w) ↔ a.h x = 3 ∧ ValAt a (x + 1) y u ∧
      ValAt a (x + 1 + u.ints.length) (y + u.flds.length) w := by
  simp only [ValAt, MVal.ints, MVal.flds, seg_cons, seg_append]
  tauto

theorem valAt_int {a : A 𝔼} {x y : ℕ} {z : ℤ} :
    ValAt a x y (.int z) ↔ a.h x = 0 ∧ a.h (x + 1) = z := by
  simp [ValAt, MVal.ints, MVal.flds, seg_cons, seg_nil]

theorem valAt_fld {a : A 𝔼} {x y : ℕ} {e : 𝔼} :
    ValAt a x y (.fld e) ↔ a.h x = 1 ∧ a.fh y = e := by
  simp [ValAt, MVal.ints, MVal.flds, seg_cons, seg_nil]

theorem valAt_nil {a : A 𝔼} {x y : ℕ} : ValAt a x y (.nil : MVal 𝔼) ↔ a.h x = 2 := by
  simp [ValAt, MVal.ints, MVal.flds, seg_cons, seg_nil]

/-- The tag of a value. -/
def tagOf : MVal 𝔼 → ℤ
  | .int _ => 0
  | .fld _ => 1
  | .nil => 2
  | .cons _ _ => 3

theorem valAt_tag {a : A 𝔼} {x y : ℕ} {v : MVal 𝔼} (h : ValAt a x y v) : a.h x = tagOf v := by
  cases v with
  | int z => exact (valAt_int.1 h).1
  | fld e => exact (valAt_fld.1 h).1
  | nil => exact valAt_nil.1 h
  | cons u w => exact (valAt_cons.1 h).1

theorem valAt_congr {a a' : A 𝔼} {x y : ℕ} {v : MVal 𝔼} (h : ValAt a x y v)
    (hh : a'.h = a.h) (hf : a'.fh = a.fh) : ValAt a' x y v := by
  unfold ValAt at *; rw [hh, hf]; exact h

/-! ## Frames -/

/-- Only the variables in `[3, L)` (and the field variables) may change. -/
structure Keep (L : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ L ≤ i → a'.v i = a.v i
  s : a'.s = a.s
  h : a'.h = a.h
  j : a'.j = a.j
  fs : a'.fs = a.fs
  fh : a'.fh = a.fh
  fx : a'.fx = a.fx

theorem Keep.rfl' (L : ℕ) (a : A 𝔼) : Keep L a a := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {L : ℕ} {a b c : A 𝔼} (h1 : Keep L a b) (h2 : Keep L b c) : Keep L a c :=
  ⟨fun i hi => (h2.v i hi).trans (h1.v i hi), h2.s.trans h1.s, h2.h.trans h1.h,
    h2.j.trans h1.j, h2.fs.trans h1.fs, h2.fh.trans h1.fh, h2.fx.trans h1.fx⟩

theorem Keep.mono {L L' : ℕ} {a b : A 𝔼} (h : Keep L a b) (hl : L ≤ L') : Keep L' a b :=
  ⟨fun i hi => h.v i (by omega), h.s, h.h, h.j, h.fs, h.fh, h.fx⟩

theorem Keep.setv {L : ℕ} {a b : A 𝔼} (h : Keep L a b) {d : ℕ} (hd : 3 ≤ d) (hd' : d < L) (z : ℤ) :
    Keep L a (b.setv d z) :=
  ⟨fun i hi => by
    show Function.update b.v d z i = a.v i
    rw [Function.update_of_ne (by omega)]; exact h.v i hi,
    h.s, h.h, h.j, h.fs, h.fh, h.fx⟩

theorem Cst.setv {a : A 𝔼} (h : Cst a) {d : ℕ} (hd : 3 ≤ d) (z : ℤ) : Cst (a.setv d z) :=
  ⟨by show Function.update a.v d z 0 = 0
      rw [Function.update_of_ne (by omega)]; exact h.z,
   by show Function.update a.v d z 1 = 1
      rw [Function.update_of_ne (by omega)]; exact h.o,
   by show Function.update a.v d z 2 = 4
      rw [Function.update_of_ne (by omega)]; exact h.f⟩

/-! ## Skipping a value -/

def mov (d s : ℕ) : Blk := vadd d s 0

def skipBody : Blk :=
  vload 6 3 ;;
  vadd 3 3 2 ;;
  Blk.ifLt 6 1
    (vadd 3 3 2 ;; vsub 5 5 1)
    (Blk.ifLt 1 6
      (vconst 7 3 ;; Blk.ifLt 6 7 (vsub 5 5 1) (vadd 5 5 1))
      (vadd 4 4 2 ;; vsub 5 5 1))

def skipLoop : Blk := Blk.whileLt 0 5 skipBody

def skip : Blk := vconst 5 1 ;; skipLoop

theorem skipBody_run {a : A 𝔼} (hc : Cst a) {x y n : ℕ} {t : ℤ} (hp : a.v 3 = hA x)
    (hq : a.v 4 = hA y) (hn : a.v 5 = (n : ℤ)) (ht : a.h x = t)
    (ht3 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) :
    RunA 𝔽 skipBody a 14 (fun a' => Cst a' ∧ Keep 8 a a' ∧
      a'.v 3 = hA (x + if t = 0 then 2 else 1) ∧
      a'.v 4 = hA (y + if t = 1 then 1 else 0) ∧
      a'.v 5 = (n : ℤ) + if t = 3 then 1 else -1) := by
  unfold skipBody
  refine (stepA (k := 12) (a' := a.setv 6 t) rfl (ht ▸ e_hload a 6 3 hp) ?_).mono (by omega)
    fun _ h => h
  have c1 : Cst (a.setv 6 t) := hc.setv (by omega) _
  refine stepA (k := 11) (a' := (a.setv 6 t).setv 3 (hA (x + 1))) rfl ?_ ?_
  ·
    rw [e_vadd]
    simp [Function.update_apply, hp, hc.f, hA_succ]
  set b := (a.setv 6 t).setv 3 (hA (x + 1)) with hb
  have cb : Cst b := c1.setv (by omega) _
  have kb : Keep 8 a b := ((Keep.rfl' 8 a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have b3 : b.v 3 = hA (x + 1) := by simp [hb]
  have b4 : b.v 4 = hA y := by simp [hb, Function.update_apply, hq]
  have b5 : b.v 5 = (n : ℤ) := by simp [hb, Function.update_apply, hn]
  have b6 : b.v 6 = t := by simp [hb, Function.update_apply]
  refine (ifA (k := 8) ?_ ?_).mono (by omega) fun _ h => h
  · intro h0
    have t0 : t = 0 := by rw [b6, cb.o] at h0; omega
    refine stepA (k := 1) (a' := b.setv 3 (hA (x + 2))) rfl ?_ ?_ |>.mono (by omega) fun _ h => h
    · rw [e_vadd]
      simp [b3, cb.f, hA_succ]
    refine lastA (a' := (b.setv 3 (hA (x + 2))).setv 5 ((n : ℤ) - 1)) rfl ?_ ?_
    · rw [e_vsub]
      simp [Function.update_apply, b5, cb.o]
    refine ⟨(cb.setv (by omega) _).setv (by omega) _,
      (kb.setv (by omega) (by omega) _).setv (by omega) (by omega) _, ?_, ?_, ?_⟩
    · simp [Function.update_apply, t0]
    · simp [Function.update_apply, b4, t0]
    · simp [t0]; ring
  · intro h0
    have t0 : t ≠ 0 := by rw [b6, cb.o] at h0; omega
    refine (ifA (k := 4) ?_ ?_).mono (by omega) fun _ h => h
    · intro h1
      have t23 : t = 2 ∨ t = 3 := by rw [b6, cb.o] at h1; omega
      refine stepA (k := 3) (a' := b.setv 7 3) rfl (e_vconst b 7 3) ?_ |>.mono (by omega)
        fun _ h => h
      have cc : Cst (b.setv 7 3) := cb.setv (by omega) _
      have kc : Keep 8 a (b.setv 7 3) := kb.setv (by omega) (by omega) _
      refine (ifA (k := 1) ?_ ?_)
      · intro h2
        have t2 : t = 2 := by simp [Function.update_apply, b6] at h2; omega
        refine lastA (a' := (b.setv 7 3).setv 5 ((n : ℤ) - 1)) rfl ?_ ?_
        · rw [e_vsub]
          simp [Function.update_apply, b5, cb.o]
        have cd : Cst ((b.setv 7 3).setv 5 ((n : ℤ) - 1)) := cc.setv (by omega) _
        refine ⟨cd, cd, kc.setv (by omega) (by omega) _, ?_, ?_, ?_⟩
        · simp [Function.update_apply, b3, t2]
        · simp [Function.update_apply, b4, t2]
        · simp [t2]; ring
      · intro h2
        have t3 : t = 3 := by simp [Function.update_apply, b6] at h2; omega
        refine lastA (a' := (b.setv 7 3).setv 5 ((n : ℤ) + 1)) rfl ?_ ?_
        · rw [e_vadd]
          simp [Function.update_apply, b5, cb.o]
        have cd : Cst ((b.setv 7 3).setv 5 ((n : ℤ) + 1)) := cc.setv (by omega) _
        refine ⟨cd, cd, cd, kc.setv (by omega) (by omega) _, ?_, ?_, ?_⟩
        · simp [Function.update_apply, b3, t3]
        · simp [Function.update_apply, b4, t3]
        · simp [t3]
    · intro h1
      have t1 : t = 1 := by rw [b6, cb.o] at h1; omega
      refine stepA (k := 1) (a' := b.setv 4 (hA (y + 1))) rfl ?_ ?_ |>.mono (by omega)
        fun _ h => h
      · rw [e_vadd]
        simp [b4, cb.f, hA_succ]
      refine lastA (a' := (b.setv 4 (hA (y + 1))).setv 5 ((n : ℤ) - 1)) rfl ?_ ?_
      · rw [e_vsub]
        simp [Function.update_apply, b5, cb.o]
      have cd : Cst ((b.setv 4 (hA (y + 1))).setv 5 ((n : ℤ) - 1)) :=
        (cb.setv (by omega) _).setv (by omega) _
      refine ⟨cd, cd, cd, (kb.setv (by omega) (by omega) _).setv (by omega) (by omega) _,
        ?_, ?_, ?_⟩
      · simp [Function.update_apply, b3, t1]
      · simp [t1]
      · simp [t1]; ring

def intsL (ws : List (MVal 𝔼)) : List ℤ := ws.flatMap MVal.ints
def fldsL (ws : List (MVal 𝔼)) : List 𝔼 := ws.flatMap MVal.flds

theorem skipLoop_run : ∀ (N : ℕ) (ws : List (MVal 𝔼)), (intsL ws).length = N →
    ∀ (a : A 𝔼) (x y : ℕ), Cst a → a.v 3 = hA x → a.v 4 = hA y → a.v 5 = (ws.length : ℤ) →
    Seg a.h x (intsL ws) →
    RunA 𝔽 skipLoop a (16 * N + 2) (fun a' => Cst a' ∧ Keep 8 a a' ∧
      a'.v 3 = hA (x + N) ∧ a'.v 4 = hA (y + (fldsL ws).length)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ws hN a x y hc hp hq hn hs
  cases ws with
  | nil =>
    simp [intsL] at hN
    subst hN
    refine whileA_exit ?_ hc ?_ (by omega)
    · rw [hc.z, hn]; simp
    · exact ⟨hc, Keep.rfl' _ _, by simpa using hp, by simpa [fldsL] using hq⟩
  | cons w ws =>
    have hpos : a.v 0 < a.v 5 := by rw [hc.z, hn]; simp
    -- one iteration
    have key : ∀ (t : ℤ) (ws' : List (MVal 𝔼)) (N' dx dy : ℕ), (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) →
        a.h x = t → dx = (if t = 0 then 2 else 1) → dy = (if t = 1 then 1 else 0) →
        (ws'.length : ℤ) = ((w :: ws).length : ℤ) + (if t = 3 then 1 else -1) →
        (intsL ws').length = N' → N = N' + dx → Seg a.h (x + dx) (intsL ws') →
        (fldsL (w :: ws)).length = (fldsL ws').length + dy →
        RunA 𝔽 skipLoop a (16 * N + 2) (fun a' => Cst a' ∧ Keep 8 a a' ∧
          a'.v 3 = hA (x + N) ∧ a'.v 4 = hA (y + (fldsL (w :: ws)).length)) := by
      intro t ws' N' dx dy ht3 ht hdx hdy hlen hN' hNN hseg hfl
      have hdx1 : 1 ≤ dx := by rw [hdx]; split <;> omega
      refine whileA_step (k1 := 14) (k2 := 16 * N' + 2) hpos ?_ (by omega)
      refine (skipBody_run hc hp hq hn ht ht3).mono le_rfl ?_
      rintro a1 ⟨c1, k1, p1, q1, n1⟩
      refine ⟨c1, ?_⟩
      rw [← hdx] at p1
      rw [← hdy] at q1
      rw [← hlen] at n1
      refine (ih N' (by omega) ws' hN' a1 (x + dx) (y + dy) c1 p1 q1 n1 (k1.h ▸ hseg)).mono le_rfl ?_
      rintro a2 ⟨c2, k2, p2, q2⟩
      refine ⟨c2, k1.trans k2, ?_, ?_⟩
      · rw [p2, hNN]; congr 1; omega
      · rw [q2, hfl]; congr 1; omega
    cases w with
    | int z =>
      simp only [intsL, List.flatMap_cons, MVal.ints, List.cons_append, List.nil_append] at hs hN
      rw [seg_cons, seg_cons] at hs
      obtain ⟨h0, _, hr⟩ := hs
      refine key 0 ws (intsL ws).length 2 0 (by simp) h0 (by simp) (by simp)
        (by simp) rfl ?_ ?_ (by simp [fldsL, MVal.flds])
      · simp only [List.length_cons] at hN; unfold intsL; omega
      · exact hr
    | fld e =>
      simp only [intsL, List.flatMap_cons, MVal.ints, List.cons_append, List.nil_append] at hs hN
      rw [seg_cons] at hs
      obtain ⟨h0, hr⟩ := hs
      refine key 1 ws (intsL ws).length 1 1 (by simp) h0 (by simp) (by simp)
        (by simp) rfl ?_ ?_ (by simp [fldsL, MVal.flds])
      · simp only [List.length_cons] at hN; unfold intsL; omega
      · exact hr
    | nil =>
      simp only [intsL, List.flatMap_cons, MVal.ints, List.cons_append, List.nil_append] at hs hN
      rw [seg_cons] at hs
      obtain ⟨h0, hr⟩ := hs
      refine key 2 ws (intsL ws).length 1 0 (by simp) h0 (by simp) (by simp)
        (by simp) rfl ?_ ?_ (by simp [fldsL, MVal.flds])
      · simp only [List.length_cons] at hN; unfold intsL; omega
      · exact hr
    | cons u v =>
      simp only [intsL, List.flatMap_cons, MVal.ints, List.cons_append, List.append_assoc]
        at hs hN
      rw [seg_cons] at hs
      obtain ⟨h0, hr⟩ := hs
      refine key 3 (u :: v :: ws) (intsL (u :: v :: ws)).length 1 0 (by simp) h0 (by simp)
        (by simp) (by simp) rfl ?_ ?_ (by simp [fldsL, MVal.flds])
      · simp only [List.length_cons] at hN
        simp only [intsL, List.flatMap_cons]
        omega
      · simpa [intsL] using hr

theorem skip_run {a : A 𝔼} (hc : Cst a) {x y : ℕ} {u : MVal 𝔼} (hp : a.v 3 = hA x)
    (hq : a.v 4 = hA y) (hs : Seg a.h x u.ints) :
    RunA 𝔽 skip a (16 * lz u + 3) (fun a' => Cst a' ∧ Keep 8 a a' ∧
      a'.v 3 = hA (x + u.ints.length) ∧ a'.v 4 = hA (y + u.flds.length)) := by
  unfold skip
  refine stepA (k := 16 * lz u + 2) (a' := a.setv 5 1) rfl (e_vconst a 5 1) ?_
  have k0 : Keep 8 a (a.setv 5 1) := (Keep.rfl' 8 a).setv (by omega) (by omega) _
  have := skipLoop_run (𝔽 := 𝔽) (lz u) [u] (by simp [intsL, lz]) (a.setv 5 1) x y
    (hc.setv (by omega) _) (by simp [Function.update_apply, hp])
    (by simp [Function.update_apply, hq]) (by simp) (by simpa [intsL] using hs)
  refine this.mono le_rfl ?_
  rintro a' ⟨c', k', p', q'⟩
  exact ⟨c', k0.trans k', p', by simpa [fldsL] using q'⟩

/-! ## Pointers to values -/

/-- The cursor points at the value `u`. -/
def Pt (a : A 𝔼) (u : MVal 𝔼) : Prop :=
  ∃ x y : ℕ, a.v 3 = hA x ∧ a.v 4 = hA y ∧ ValAt a x y u

/-- The variables `g, g+1` point at the value `u`. -/
def GP (a : A 𝔼) (g : ℕ) (u : MVal 𝔼) : Prop :=
  ∃ x y : ℕ, a.v g = hA x ∧ a.v (g + 1) = hA y ∧ ValAt a x y u

def save (g : ℕ) : Blk := mov g 3 ;; mov (g + 1) 4
def load (g : ℕ) : Blk := mov 3 g ;; mov 4 (g + 1)
def car : Blk := vadd 3 3 2
def cdr : Blk := car ;; skip

theorem mov_run {a : A 𝔼} (hc : Cst a) (d s : ℕ) :
    RunA 𝔽 (mov d s) a 1 (fun a' => a' = a.setv d (a.v s)) := by
  refine lastA (a' := a.setv d (a.v s)) rfl ?_ rfl
  rw [e_vadd, hc.z, add_zero]

theorem load_run {a : A 𝔼} (hc : Cst a) {g : ℕ} (hg : 8 ≤ g) {u : MVal 𝔼} (h : GP a g u) :
    RunA 𝔽 (load g) a 2 (fun a' => Cst a' ∧ Keep 8 a a' ∧ Pt a' u) := by
  obtain ⟨x, y, p, q, v⟩ := h
  unfold load
  refine seqA' (k1 := 1) (k2 := 1) (mov_run hc 3 g) (fun a1 h1 => ?_) le_rfl
  subst h1
  have c1 := hc.setv (d := 3) (by omega) (a.v g)
  refine (mov_run c1 4 (g + 1)).mono le_rfl ?_
  rintro a2 rfl
  have k : Keep 8 a ((a.setv 3 (a.v g)).setv 4 ((a.setv 3 (a.v g)).v (g + 1))) :=
    ((Keep.rfl' 8 a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  refine ⟨c1.setv (by omega) _, k, x, y, ?_, ?_, valAt_congr v k.h k.fh⟩
  · simp [Function.update_apply, p]
  · simp [Function.update_apply, show g + 1 ≠ 3 by omega, q]

theorem car_run {a : A 𝔼} (hc : Cst a) {u w : MVal 𝔼} (h : Pt a (.cons u w)) :
    RunA 𝔽 car a 1 (fun a' => Cst a' ∧ Keep 8 a a' ∧ Pt a' u) := by
  obtain ⟨x, y, p, q, v⟩ := h
  refine lastA (a' := a.setv 3 (hA (x + 1))) rfl ?_ ?_
  · rw [e_vadd, p, hc.f, hA_succ]
  have k : Keep 8 a (a.setv 3 (hA (x + 1))) := (Keep.rfl' 8 a).setv (by omega) (by omega) _
  exact ⟨hc.setv (by omega) _, k, x + 1, y, by simp, by simp [Function.update_apply, q],
    valAt_congr (valAt_cons.1 v).2.1 k.h k.fh⟩

theorem cdr_run {a : A 𝔼} (hc : Cst a) {u w : MVal 𝔼} (h : Pt a (.cons u w)) :
    RunA 𝔽 cdr a (16 * lz u + 4) (fun a' => Cst a' ∧ Keep 8 a a' ∧ Pt a' w) := by
  obtain ⟨x, y, p, q, v⟩ := h
  obtain ⟨_, vu, vw⟩ := valAt_cons.1 v
  unfold cdr car
  refine stepA (k := 16 * lz u + 3) (a' := a.setv 3 (hA (x + 1))) rfl ?_ ?_
  · rw [e_vadd, p, hc.f, hA_succ]
  have k : Keep 8 a (a.setv 3 (hA (x + 1))) := (Keep.rfl' 8 a).setv (by omega) (by omega) _
  refine (skip_run (u := u) (x := x + 1) (y := y) (hc.setv (by omega) _) (by simp)
    (by simp [Function.update_apply, q]) vu.1).mono le_rfl ?_
  rintro a' ⟨c', k', p', q'⟩
  have kk := k.trans k'
  exact ⟨c', kk, _, _, p', q', valAt_congr vw kk.h kk.fh⟩

end RoundOptVSS.Supplement.DevLC
end

section
/-!
For-loops, list navigation (`seek`, `count`) and the serialisers writing into the simulated
registers.
-/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## For loops -/

def forUp (c n : ℕ) (b : Blk) : Blk := vconst c 0 ;; Blk.whileLt c n (b ;; vadd c c 1)

theorem forUp_run {c n : ℕ} {b : Blk} {a : A 𝔼} {k K : ℕ} (N : ℕ) (I : ℕ → A 𝔼 → Prop)
    {Q : A 𝔼 → Prop} (hc : 3 ≤ c) (h0 : I 0 (a.setv c 0))
    (hI : ∀ t ≤ N, ∀ a, I t a → Cst a ∧ a.v c = (t : ℤ) ∧ a.v n = (N : ℤ))
    (hstep : ∀ t < N, ∀ a, I t a → RunA 𝔽 b a k (fun a' =>
      Cst a' ∧ a'.v c = (t : ℤ) ∧ I (t + 1) (a'.setv c ((t : ℤ) + 1))))
    (hq : ∀ a, I N a → Q a) (hK : N * (k + 3) + 3 ≤ K) : RunA 𝔽 (forUp c n b) a K Q := by
  unfold forUp
  refine stepA (k := N * (k + 3) + 2) (a' := a.setv c 0) rfl (e_vconst a c 0) ?_ |>.mono
    (by omega) fun _ h => h
  refine whileA_count (c := k + 1) N I h0 ?_ (fun t ht a h => (hI t ht a h).1) ?_ hq le_rfl
  · intro t ht a h
    obtain ⟨_, h1, h2⟩ := hI t ht.le a h
    refine ⟨by rw [h1, h2]; exact_mod_cast ht, ?_⟩
    refine seqA' (hstep t ht a h) (fun a' h' => ?_) le_rfl
    obtain ⟨c', hc', hI'⟩ := h'
    refine lastA (a' := a'.setv c ((t : ℤ) + 1)) rfl ?_ hI'
    rw [e_vadd, hc', c'.o]
  · intro a h
    obtain ⟨_, h1, h2⟩ := hI N le_rfl a h
    rw [h1, h2]; omega

/-! ## Navigation in lists -/

theorem lz_cons (u w : MVal 𝔼) : lz (MVal.cons u w) = 1 + lz u + lz w := by
  simp [lz, MVal.ints]; omega

theorem lz_pos (u : MVal 𝔼) : 1 ≤ lz u := by
  cases u <;> simp [lz, MVal.ints]

theorem lz_ofList_drop (vs : List (MVal 𝔼)) (K : ℕ) :
    lz (MVal.ofList (vs.drop K)) ≤ lz (MVal.ofList vs) := by
  induction vs generalizing K with
  | nil => simp
  | cons v vs ih =>
    cases K with
    | zero => simp
    | succ K =>
      rw [List.drop_succ_cons]
      refine (ih K).trans ?_
      simp only [MVal.ofList, lz_cons]; omega

theorem length_le_lz (vs : List (MVal 𝔼)) : vs.length ≤ lz (MVal.ofList vs) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [MVal.ofList, lz_cons, List.length_cons]
    have := lz_pos v
    omega

theorem lz_mem (vs : List (MVal 𝔼)) (v : MVal 𝔼) (h : v ∈ vs) : lz v ≤ lz (MVal.ofList vs) := by
  induction vs with
  | nil => simp at h
  | cons w vs ih =>
    simp only [MVal.ofList, lz_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- `15 := tag at the cursor`. -/
def peek : Blk := vload 15 3

theorem peek_run {a : A 𝔼} (hc : Cst a) {u : MVal 𝔼} (h : Pt a u) :
    RunA 𝔽 peek a 1 (fun a' => Cst a' ∧ Keep 16 a a' ∧ Pt a' u ∧ a'.v 15 = tagOf u ∧
      a'.v 14 = a.v 14 ∧ (∀ i, i ≠ 15 → a'.v i = a.v i)) := by
  obtain ⟨x, y, p, q, v⟩ := h
  refine lastA (a' := a.setv 15 (tagOf u)) rfl ?_ ?_
  · rw [← valAt_tag v]; exact e_hload a 15 3 p
  have k : Keep 16 a (a.setv 15 (tagOf u)) := (Keep.rfl' 16 a).setv (by omega) (by omega) _
  exact ⟨hc.setv (by omega) _, k, ⟨x, y, by simp [Function.update_apply, p],
    by simp [Function.update_apply, q], valAt_congr v k.h k.fh⟩, by simp,
    by simp [Function.update_apply], fun i h => Function.update_of_ne h _ _⟩

theorem Pt.keep_vars {a a' : A 𝔼} {u : MVal 𝔼} (h : Pt a u) (h3 : a'.v 3 = a.v 3)
    (h4 : a'.v 4 = a.v 4) (hh : a'.h = a.h) (hf : a'.fh = a.fh) : Pt a' u := by
  obtain ⟨x, y, p, q, v⟩ := h
  exact ⟨x, y, h3.trans p, h4.trans q, valAt_congr v hh hf⟩

/-- Advance to the next element, if any. -/
def adv : Blk := peek ;; Blk.ifLt 14 15 cdr Blk.skip

theorem adv_run {a : A 𝔼} (hc : Cst a) {vs : List (MVal 𝔼)} (h : Pt a (MVal.ofList vs))
    (h14 : a.v 14 = 2) :
    RunA 𝔽 adv a (16 * lz (MVal.ofList vs) + 8) (fun a' => Cst a' ∧ Keep 16 a a' ∧
      Pt a' (MVal.ofList (vs.drop 1)) ∧ a'.v 14 = 2 ∧
      (∀ i, 8 ≤ i → i ≠ 14 → i ≠ 15 → a'.v i = a.v i)) := by
  unfold adv
  refine seqA' (k1 := 1) (k2 := 16 * lz (MVal.ofList vs) + 6) (peek_run hc h) ?_ (by omega)
  rintro a1 ⟨c1, k1, p1, t1, e14, f0⟩
  have f1 : ∀ i, 8 ≤ i → i ≠ 14 → i ≠ 15 → a1.v i = a.v i := fun i _ _ h => f0 i h
  cases vs with
  | nil =>
    refine (ifA (k := 16 * lz (MVal.ofList ([] : List (MVal 𝔼))) + 4) ?_ ?_).mono (by omega)
      fun _ h => h
    · intro hlt; rw [e14, h14, t1] at hlt; simp [MVal.ofList, tagOf] at hlt
    · intro _
      exact skipA ⟨c1, c1, k1, by simpa using p1, e14.trans h14, f1⟩
  | cons v vs =>
    refine (ifA (k := 16 * lz (MVal.ofList (v :: vs)) + 4) ?_ ?_).mono (by omega) fun _ h => h
    · intro _
      refine (cdr_run c1 (u := v) (w := MVal.ofList vs) p1).mono ?_ ?_
      · simp only [MVal.ofList, lz_cons]; omega
      rintro a2 ⟨c2, k2, p2⟩
      exact ⟨c2, k1.trans (k2.mono (by omega)), by simpa using p2,
        (k2.v 14 (by omega)).trans (e14.trans h14),
        fun i h1 h2 h3 => (k2.v i (by omega)).trans (f1 i h1 h2 h3)⟩
    · intro hn; rw [e14, h14, t1] at hn; simp [MVal.ofList, tagOf] at hn

/-- Move the cursor from a list to its `K`-th tail, `K` in variable `kv`. -/
def seek (kv : ℕ) : Blk := vconst 14 2 ;; forUp 21 kv adv

theorem seek_run {a : A 𝔼} (hc : Cst a) {vs : List (MVal 𝔼)} (h : Pt a (MVal.ofList vs))
    {kv K : ℕ} (hkv : 22 ≤ kv) (hK : a.v kv = (K : ℤ)) :
    RunA 𝔽 (seek kv) a (K * (16 * lz (MVal.ofList vs) + 11) + 4) (fun a' => Cst a' ∧
      Keep 22 a a' ∧ Pt a' (MVal.ofList (vs.drop K)) ∧
      (∀ i, 8 ≤ i → i ≠ 14 → i ≠ 15 → i ≠ 21 → a'.v i = a.v i)) := by
  unfold seek
  refine stepA (k := K * (16 * lz (MVal.ofList vs) + 11) + 3) (a' := a.setv 14 2) rfl
    (e_vconst a 14 2) ?_ |>.mono (by omega) fun _ h => h
  have k0 : Keep 22 a (a.setv 14 2) := (Keep.rfl' 22 a).setv (by omega) (by omega) _
  have c0 : Cst (a.setv 14 2) := hc.setv (by omega) _
  refine forUp_run (k := 16 * lz (MVal.ofList vs) + 8) K
    (fun t b => Cst b ∧ b.v 21 = (t : ℤ) ∧ b.v kv = (K : ℤ) ∧ Keep 22 a b ∧
      Pt b (MVal.ofList (vs.drop t)) ∧ b.v 14 = 2 ∧
      (∀ i, 8 ≤ i → i ≠ 14 → i ≠ 15 → i ≠ 21 → b.v i = a.v i)) (by omega) ?_ ?_ ?_ ?_ le_rfl
  · refine ⟨c0.setv (by omega) _, by simp, ?_, k0.setv (by omega) (by omega) _, ?_, ?_, ?_⟩
    rotate_left 3
    · intro i _ h2 _ h4
      simp [Function.update_apply, h2, h4]
    · simp [Function.update_apply, show kv ≠ 21 by omega, show kv ≠ 14 by omega, hK]
    · have : Pt a (MVal.ofList (vs.drop 0)) := by simpa using h
      exact this.keep_vars (by simp [Function.update_apply]) (by simp [Function.update_apply])
        rfl rfl
    · simp [Function.update_apply]
  · rintro t _ b ⟨c, h1, h2, _⟩
    exact ⟨c, h1, h2⟩
  · rintro t ht b ⟨c, h1, h2, k, p, e, f⟩
    refine (adv_run c p e).mono ?_ ?_
    · have := lz_ofList_drop vs t; omega
    rintro b' ⟨c', k', p', e', f'⟩
    refine ⟨c', (f' 21 (by omega) (by omega) (by omega)).trans h1, c'.setv (by omega) _, by simp,
      ?_, (k.trans (k'.mono (by omega))).setv (by omega) (by omega) _, ?_, ?_, ?_⟩
    rotate_left 3
    · intro i q1 q2 q3 q4
      show Function.update b'.v 21 _ i = a.v i
      rw [Function.update_of_ne q4, f' i q1 q2 q3]
      exact f i q1 q2 q3 q4
    · simp [Function.update_apply, show kv ≠ 21 by omega, (k'.v kv (by omega)), h2]
    · rw [List.drop_drop] at p'
      exact p'.keep_vars (by simp [Function.update_apply]) (by simp [Function.update_apply])
        rfl rfl
    · simp [Function.update_apply, e']
  · rintro b ⟨c, _, _, k, p, _, f⟩
    exact ⟨c, k, p, f⟩

/-- Count the elements of the list at the cursor into variable `22`. -/
def count : Blk :=
  vconst 22 0 ;; vconst 14 2 ;; peek ;; Blk.whileLt 14 15 (cdr ;; vadd 22 22 1 ;; peek)

theorem countLoop_run (N : ℕ) : ∀ (vs : List (MVal 𝔼)) (d : ℕ) (a : A 𝔼), Cst a →
    Pt a (MVal.ofList vs) → a.v 14 = 2 → a.v 15 = tagOf (MVal.ofList vs) →
    a.v 22 = (d : ℤ) → lz (MVal.ofList vs) ≤ N →
    RunA 𝔽 (Blk.whileLt 14 15 (cdr ;; vadd 22 22 1 ;; peek)) a (vs.length * (16 * N + 10) + 2)
      (fun a' => Cst a' ∧ Keep 23 a a' ∧ Pt a' (MVal.nil) ∧
        a'.v 22 = ((d + vs.length : ℕ) : ℤ)) := by
  intro vs
  induction vs with
  | nil =>
    intro d a hc p h14 h15 h22 _
    refine whileA_exit ?_ hc ⟨hc, Keep.rfl' _ _, p, by simpa using h22⟩ (by omega)
    rw [h14, h15]; simp [MVal.ofList, tagOf]
  | cons v vs ih =>
    intro d a hc p h14 h15 h22 hN
    have hlt : a.v 14 < a.v 15 := by rw [h14, h15]; simp [MVal.ofList, tagOf]
    have hN' : lz (MVal.ofList vs) ≤ N := by
      simp only [MVal.ofList, lz_cons] at hN; omega
    refine whileA_step (k1 := 16 * N + 8) (k2 := vs.length * (16 * N + 10) + 2) hlt ?_
      (by simp only [List.length_cons]; ring_nf; omega)
    refine seqA' (k1 := 16 * lz v + 4) (k2 := 2) (cdr_run hc (u := v) (w := MVal.ofList vs) p)
      ?_ (by simp only [MVal.ofList, lz_cons] at hN; omega)
    rintro a1 ⟨c1, k1, p1⟩
    have e22 : a1.v 22 = (d : ℤ) := (k1.v 22 (by omega)).trans h22
    refine stepA (k := 1) (a' := a1.setv 22 ((d + 1 : ℕ) : ℤ)) rfl ?_ ?_
    · rw [e_vadd, e22, c1.o]; rfl
    have c2 : Cst (a1.setv 22 ((d + 1 : ℕ) : ℤ)) := c1.setv (by omega) _
    have p2 : Pt (a1.setv 22 ((d + 1 : ℕ) : ℤ)) (MVal.ofList vs) :=
      p1.keep_vars (by simp [Function.update_apply]) (by simp [Function.update_apply]) rfl rfl
    refine (peek_run c2 p2).mono le_rfl ?_
    rintro a3 ⟨c3, k3, p3, t3, e14, _⟩
    have k03 : Keep 23 a a3 :=
      ((k1.mono (by omega : 8 ≤ 23)).setv (by omega : 3 ≤ 22) (by omega) _).trans
        (k3.mono (by omega))
    refine ⟨c3, (ih (d + 1) a3 c3 p3 ?_ t3 ?_ hN').mono le_rfl ?_⟩
    · rw [e14]
      show Function.update a1.v 22 ((d + 1 : ℕ) : ℤ) 14 = 2
      rw [Function.update_of_ne (by omega)]
      exact (k1.v 14 (by omega)).trans h14
    · rw [k3.v 22 (by omega)]; simp
    rintro a4 ⟨c4, k4, p4, n4⟩
    refine ⟨c4, k03.trans k4, p4, ?_⟩
    rw [n4]; congr 1; simp only [List.length_cons]; omega

theorem count_run {a : A 𝔼} (hc : Cst a) {vs : List (MVal 𝔼)} (h : Pt a (MVal.ofList vs)) :
    RunA 𝔽 count a (vs.length * (16 * lz (MVal.ofList vs) + 10) + 5) (fun a' => Cst a' ∧
      Keep 23 a a' ∧ Pt a' (MVal.nil) ∧ a'.v 22 = (vs.length : ℤ)) := by
  unfold count
  refine stepA (k := vs.length * (16 * lz (MVal.ofList vs) + 10) + 4) (a' := a.setv 22 0) rfl
    (e_vconst a 22 0) ?_ |>.mono (by omega) fun _ h => h
  refine stepA (k := vs.length * (16 * lz (MVal.ofList vs) + 10) + 3)
    (a' := (a.setv 22 0).setv 14 2) rfl (e_vconst _ 14 2) ?_ |>.mono (by omega) fun _ h => h
  have c1 : Cst ((a.setv 22 0).setv 14 2) := (hc.setv (by omega) _).setv (by omega) _
  have k1 : Keep 23 a ((a.setv 22 0).setv 14 2) :=
    ((Keep.rfl' 23 a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have p1 : Pt ((a.setv 22 0).setv 14 2) (MVal.ofList vs) :=
    h.keep_vars (by simp [Function.update_apply]) (by simp [Function.update_apply]) rfl rfl
  refine seqA' (k1 := 1) (k2 := vs.length * (16 * lz (MVal.ofList vs) + 10) + 2)
    (peek_run c1 p1) ?_ (by omega)
  rintro a3 ⟨c3, k3, p3, t3, e14, _⟩
  refine (countLoop_run (lz (MVal.ofList vs)) vs 0 a3 c3 p3 ?_ t3 ?_ le_rfl).mono le_rfl ?_
  · rw [e14]; simp
  · rw [k3.v 22 (by omega)]; simp [Function.update_apply]
  rintro a4 ⟨c4, k4, p4, n4⟩
  exact ⟨c4, (k1.trans (k3.mono (by omega))).trans k4, p4, by simpa using n4⟩

/-! ## Serialisers -/

/-- `a'` is `a` after writing `li`, `lf` at the output cursor; variables `[3, L)` are scratch. -/
structure Wrote (L : ℕ) (a a' : A 𝔼) (di df : ℕ) (li : List ℤ) (lf : List 𝔼) : Prop where
  pi : a'.v 8 = sA (di + li.length)
  pf : a'.v 10 = sA (df + lf.length)
  v : ∀ i, i < 3 ∨ L ≤ i → a'.v i = a.v i
  s : a'.s = wr a.s di li
  fs : a'.fs = wr a.fs df lf
  h : a'.h = a.h
  j : a'.j = a.j
  fh : a'.fh = a.fh
  fx : a'.fx = a.fx

variable (𝔽) in
def Em (L : ℕ) (b : Blk) (a : A 𝔼) (li : List ℤ) (lf : List 𝔼) (k : ℕ) : Prop :=
  ∀ di df : ℕ, a.v 8 = sA di → a.v 10 = sA df →
    RunA 𝔽 b a k (fun a' => Cst a' ∧ Wrote L a a' di df li lf)

theorem Em.mono {L L' : ℕ} {b : Blk} {a : A 𝔼} {li : List ℤ} {lf : List 𝔼} {k k' : ℕ}
    (h : Em 𝔽 L b a li lf k) (hL : L ≤ L') (hk : k ≤ k') : Em 𝔽 L' b a li lf k' :=
  fun di df h1 h2 => (h di df h1 h2).mono hk fun _ ⟨c, w⟩ =>
    ⟨c, w.pi, w.pf, fun i hi => w.v i (by omega), w.s, w.fs, w.h, w.j, w.fh, w.fx⟩

/-- What survives an emitter: the heap and the variables from `L` on. -/
structure Same (L : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ L ≤ i → i ≠ 8 → i ≠ 10 → a'.v i = a.v i
  h : a'.h = a.h
  j : a'.j = a.j
  fh : a'.fh = a.fh
  fx : a'.fx = a.fx

theorem Wrote.same {L : ℕ} {a a' : A 𝔼} {di df : ℕ} {li : List ℤ} {lf : List 𝔼}
    (w : Wrote L a a' di df li lf) : Same L a a' :=
  ⟨fun i hi _ _ => w.v i hi, w.h, w.j, w.fh, w.fx⟩

theorem Em.seq {L : ℕ} {b1 b2 : Blk} {a : A 𝔼} {l1 l2 : List ℤ} {f1 f2 : List 𝔼} {k1 k2 : ℕ}
    (h1 : Em 𝔽 L b1 a l1 f1 k1)
    (h2 : ∀ a1, Cst a1 → Same L a a1 → Em 𝔽 L b2 a1 l2 f2 k2) :
    Em 𝔽 L (b1 ;; b2) a (l1 ++ l2) (f1 ++ f2) (k1 + k2) := by
  intro di df hd hf
  refine seqA (h1 di df hd hf) ?_
  rintro a1 ⟨c1, w1⟩
  refine (h2 a1 c1 w1.same _ _ w1.pi w1.pf).mono le_rfl ?_
  rintro a2 ⟨c2, w2⟩
  refine ⟨c2, ?_, ?_, fun i hi => (w2.v i hi).trans (w1.v i hi), ?_, ?_, w2.h.trans w1.h,
    w2.j.trans w1.j, w2.fh.trans w1.fh, w2.fx.trans w1.fx⟩
  · rw [w2.pi, List.length_append, Nat.add_assoc]
  · rw [w2.pf, List.length_append, Nat.add_assoc]
  · rw [w2.s, w1.s, wr_append]
  · rw [w2.fs, w1.fs, wr_append]

theorem Em.cast {L : ℕ} {b : Blk} {a : A 𝔼} {li li' : List ℤ} {lf lf' : List 𝔼} {k k' : ℕ}
    (h : Em 𝔽 L b a li lf k) (e1 : li = li') (e2 : lf = lf') (hk : k ≤ k') :
    Em 𝔽 L b a li' lf' k' := by
  subst e1 e2; exact h.mono le_rfl hk

def emTag (c : ℤ) : Blk := vconst 6 c ;; vstore 8 6 ;; vadd 8 8 2

theorem emTag_em {a : A 𝔼} (hc : Cst a) (c : ℤ) : Em 𝔽 20 (emTag c) a [c] [] 3 := by
  intro di df hd hf
  unfold emTag
  refine stepA (k := 2) (a' := a.setv 6 c) rfl (e_vconst a 6 c) ?_
  have h8 : (a.setv 6 c).v 8 = sA di := by simp [Function.update_apply, hd]
  refine stepA (k := 1)
    (a' := { a.setv 6 c with s := Function.update a.s di c }) rfl ?_ ?_
  · rw [e_sstore _ 8 6 h8]; simp
  refine lastA (a' := ({ a.setv 6 c with s := Function.update a.s di c }).setv 8 (sA (di + 1)))
    rfl ?_ ?_
  · rw [e_vadd]
    simp [Function.update_apply, hd, hc.f, sA_succ]
  have c1 : Cst (({ a.setv 6 c with s := Function.update a.s di c }).setv 8 (sA (di + 1))) :=
    ⟨by simp [Function.update_apply, hc.z], by simp [Function.update_apply, hc.o],
      by simp [Function.update_apply, hc.f]⟩
  refine ⟨c1, by simp, by simp [Function.update_apply, hf], ?_, by simp [wr_one],
    by simp, rfl, rfl, rfl, rfl⟩
  intro i hi
  simp [Function.update_apply, show i ≠ 8 by omega, show i ≠ 6 by omega]

/-- Emit the integer held in variable `x`. -/
def emVar (x : ℕ) : Blk := vstore 8 x ;; vadd 8 8 2

theorem emVar_em {a : A 𝔼} (hc : Cst a) (x : ℕ) : Em 𝔽 20 (emVar x) a [a.v x] [] 2 := by
  intro di df hd hf
  unfold emVar
  refine stepA (k := 1) (a' := { a with s := Function.update a.s di (a.v x) }) rfl
    (e_sstore a 8 x hd) ?_
  refine lastA (a' := ({ a with s := Function.update a.s di (a.v x) }).setv 8 (sA (di + 1)))
    rfl ?_ ?_
  · rw [e_vadd]
    simp [hd, hc.f, sA_succ]
  have c1 : Cst (({ a with s := Function.update a.s di (a.v x) }).setv 8 (sA (di + 1))) :=
    ⟨by simp [Function.update_apply, hc.z], by simp [Function.update_apply, hc.o],
      by simp [Function.update_apply, hc.f]⟩
  refine ⟨c1, by simp, by simp [Function.update_apply, hf], ?_, by simp [wr_one],
    by simp, rfl, rfl, rfl, rfl⟩
  intro i hi
  simp [Function.update_apply, show i ≠ 8 by omega]

/-- Emit the field element whose heap address is in variable `p`. -/
def emFld (p : ℕ) : Blk := floadB 0 p ;; fstoreB 10 0 ;; vadd 10 10 2

theorem emFld_em {a : A 𝔼} (hc : Cst a) (p y : ℕ) (hp : a.v p = hA y) :
    Em 𝔽 20 (emFld p) a [] [a.fh y] 3 := by
  intro di df hd hf
  unfold emFld
  have hd' : (a.setfv 0 (a.fh y)).v 10 = sA df := hf
  refine stepA (k := 2) (a' := a.setfv 0 (a.fh y)) rfl (e_fhload a 0 p hp) ?_
  refine stepA (k := 1)
    (a' := { a.setfv 0 (a.fh y) with fs := Function.update a.fs df (a.fh y) }) rfl ?_ ?_
  · rw [e_fsstore (a.setfv 0 (a.fh y)) 10 0 hd']; simp
  refine lastA (a' := ({ a.setfv 0 (a.fh y) with fs := Function.update a.fs df (a.fh y) }).setv
    10 (sA (df + 1))) rfl ?_ ?_
  · rw [e_vadd]
    simp [hf, hc.f, sA_succ]
  have c1 : Cst (({ a.setfv 0 (a.fh y) with fs := Function.update a.fs df (a.fh y) }).setv
    10 (sA (df + 1))) :=
    ⟨by simp [Function.update_apply, hc.z], by simp [Function.update_apply, hc.o],
      by simp [Function.update_apply, hc.f]⟩
  refine ⟨c1, by simp [Function.update_apply, hd], by simp, ?_, by simp,
    by simp [wr_one], rfl, rfl, rfl, rfl⟩
  intro i hi
  simp [Function.update_apply, show i ≠ 10 by omega]

/-! ### Copying a value -/

def copyI : Blk := Blk.whileLt 3 9 (vload 6 3 ;; vstore 8 6 ;; vadd 3 3 2 ;; vadd 8 8 2)
def copyF : Blk := Blk.whileLt 4 11 (floadB 0 4 ;; fstoreB 10 0 ;; vadd 4 4 2 ;; vadd 10 10 2)

theorem copyI_run (li : List ℤ) : ∀ (a : A 𝔼) (x di : ℕ), Cst a → a.v 3 = hA x →
    a.v 9 = hA (x + li.length) → a.v 8 = sA di → Seg a.h x li →
    RunA 𝔽 copyI a (li.length * 6 + 2) (fun a' => Cst a' ∧ (∀ i, i ≠ 3 → i ≠ 6 → i ≠ 8 →
      a'.v i = a.v i) ∧ a'.v 8 = sA (di + li.length) ∧ a'.s = wr a.s di li ∧ a'.h = a.h ∧
      a'.j = a.j ∧ a'.fs = a.fs ∧ a'.fh = a.fh ∧ a'.fx = a.fx) := by
  induction li with
  | nil =>
    intro a x di hc h3 h9 h8 _
    refine whileA_exit ?_ hc ⟨hc, fun _ _ _ _ => rfl, by simpa using h8, by simp,
      rfl, rfl, rfl, rfl, rfl⟩ (by omega)
    rw [h3, h9]; simp
  | cons c li ih =>
    intro a x di hc h3 h9 h8 hs
    rw [seg_cons] at hs
    have hlt : a.v 3 < a.v 9 := by rw [h3, h9, hA_lt]; simp
    refine whileA_step (k1 := 4) (k2 := li.length * 6 + 2) hlt ?_
      (by simp only [List.length_cons]; omega)
    refine stepA (k := 3) (a' := a.setv 6 c) rfl (hs.1 ▸ e_hload a 6 3 h3) ?_
    set a1 : A 𝔼 := { a.setv 6 c with s := Function.update a.s di c } with ha1
    refine stepA (k := 2) (a' := a1) rfl ?_ ?_
    · rw [e_sstore (a.setv 6 c) 8 6 (k := di) (by simp [Function.update_apply, h8])]
      simp [ha1]
    set a2 := a1.setv 3 (hA (x + 1)) with ha2
    refine stepA (k := 1) (a' := a2) rfl ?_ ?_
    · rw [e_vadd]
      simp [ha2, ha1, Function.update_apply, h3, hc.f, hA_succ]
    set a3 := a2.setv 8 (sA (di + 1)) with ha3
    refine lastA (a' := a3) rfl ?_ ?_
    · rw [e_vadd]
      simp [ha3, ha2, ha1, Function.update_apply, h8, hc.f, sA_succ]
    have hv : ∀ i, i ≠ 3 → i ≠ 6 → i ≠ 8 → a3.v i = a.v i := by
      intro i e1 e2 e3
      simp [ha3, ha2, ha1, Function.update_apply, e1, e2, e3]
    have c3 : Cst a3 := ⟨(hv 0 (by omega) (by omega) (by omega)).trans hc.z,
      (hv 1 (by omega) (by omega) (by omega)).trans hc.o,
      (hv 2 (by omega) (by omega) (by omega)).trans hc.f⟩
    refine ⟨c3, (ih a3 (x + 1) (di + 1) c3 ?_ ?_ ?_ hs.2).mono le_rfl ?_⟩
    · simp [ha3, ha2, Function.update_apply]
    · rw [hv 9 (by omega) (by omega) (by omega), h9]; congr 1; simp only [List.length_cons]; omega
    · simp [ha3]
    rintro a4 ⟨c4, v4, p4, s4, h4, j4, fs4, fh4, fx4⟩
    refine ⟨c4, fun i e1 e2 e3 => (v4 i e1 e2 e3).trans (hv i e1 e2 e3), ?_, ?_, h4, j4, fs4,
      fh4, fx4⟩
    · rw [p4]; congr 1; simp only [List.length_cons]; omega
    · rw [s4]
      show wr (Function.update a.s di c) (di + 1) li = wr a.s di (c :: li)
      rw [wr_one, show di + 1 = di + [c].length by simp, wr_append]
      rfl

theorem copyF_run (lf : List 𝔼) : ∀ (a : A 𝔼) (y df : ℕ), Cst a → a.v 4 = hA y →
    a.v 11 = hA (y + lf.length) → a.v 10 = sA df → Seg a.fh y lf →
    RunA 𝔽 copyF a (lf.length * 6 + 2) (fun a' => Cst a' ∧ (∀ i, i ≠ 4 → i ≠ 10 →
      a'.v i = a.v i) ∧ a'.v 10 = sA (df + lf.length) ∧ a'.s = a.s ∧ a'.h = a.h ∧
      a'.j = a.j ∧ a'.fs = wr a.fs df lf ∧ a'.fh = a.fh ∧ a'.fx = a.fx) := by
  induction lf with
  | nil =>
    intro a y df hc h4 h11 h10 _
    refine whileA_exit ?_ hc ⟨hc, fun _ _ _ => rfl, by simpa using h10, rfl,
      rfl, rfl, by simp, rfl, rfl⟩ (by omega)
    rw [h4, h11]; simp
  | cons c lf ih =>
    intro a y df hc h4 h11 h10 hs
    rw [seg_cons] at hs
    have hlt : a.v 4 < a.v 11 := by rw [h4, h11, hA_lt]; simp
    refine whileA_step (k1 := 4) (k2 := lf.length * 6 + 2) hlt ?_
      (by simp only [List.length_cons]; omega)
    refine stepA (k := 3) (a' := a.setfv 0 c) rfl (hs.1 ▸ e_fhload a 0 4 h4) ?_
    set a1 : A 𝔼 := { a.setfv 0 c with fs := Function.update a.fs df c } with ha1
    refine stepA (k := 2) (a' := a1) rfl ?_ ?_
    · rw [e_fsstore (a.setfv 0 c) 10 0 (k := df) h10]
      simp [ha1]
    set a2 := a1.setv 4 (hA (y + 1)) with ha2
    refine stepA (k := 1) (a' := a2) rfl ?_ ?_
    · rw [e_vadd]
      simp [ha2, ha1, h4, hc.f, hA_succ]
    set a3 := a2.setv 10 (sA (df + 1)) with ha3
    refine lastA (a' := a3) rfl ?_ ?_
    · rw [e_vadd]
      simp [ha3, ha2, ha1, Function.update_apply, h10, hc.f, sA_succ]
    have hv : ∀ i, i ≠ 4 → i ≠ 10 → a3.v i = a.v i := by
      intro i e1 e2
      simp [ha3, ha2, ha1, Function.update_apply, e1, e2]
    have c3 : Cst a3 := ⟨(hv 0 (by omega) (by omega)).trans hc.z,
      (hv 1 (by omega) (by omega)).trans hc.o, (hv 2 (by omega) (by omega)).trans hc.f⟩
    refine ⟨c3, (ih a3 (y + 1) (df + 1) c3 ?_ ?_ ?_ hs.2).mono le_rfl ?_⟩
    · simp [ha3, ha2, Function.update_apply]
    · rw [hv 11 (by omega) (by omega), h11]; congr 1; simp only [List.length_cons]; omega
    · simp [ha3]
    rintro a4 ⟨c4, v4, p4, s4, h4', j4, fs4, fh4, fx4⟩
    refine ⟨c4, fun i e1 e2 => (v4 i e1 e2).trans (hv i e1 e2), ?_, s4, h4', j4, ?_, fh4, fx4⟩
    · rw [p4]; congr 1; simp only [List.length_cons]; omega
    · rw [fs4]
      show wr (Function.update a.fs df c) (df + 1) lf = wr a.fs df (c :: lf)
      rw [wr_one, show df + 1 = df + [c].length by simp, wr_append]
      rfl

/-- Copy the value at the cursor to the output. -/
def copyVal : Blk :=
  mov 12 3 ;; mov 13 4 ;; skip ;; mov 9 3 ;; mov 11 4 ;; mov 3 12 ;; mov 4 13 ;; copyI ;; copyF

theorem copyVal_em {a : A 𝔼} (hc : Cst a) {u : MVal 𝔼} (h : Pt a u) :
    Em 𝔽 20 copyVal a u.ints u.flds (28 * lz u + 15) := by
  intro di df hd hf
  have hfl := flds_le_ints u
  have hlz : lz u = u.ints.length := rfl
  obtain ⟨x, y, p3, p4, val⟩ := h
  unfold copyVal
  refine seqA' (k1 := 1) (k2 := 28 * lz u + 14) (mov_run hc 12 3) ?_ (by omega)
  rintro a1 rfl
  have c1 := hc.setv (d := 12) (by omega) (a.v 3)
  refine seqA' (k1 := 1) (k2 := 28 * lz u + 13) (mov_run c1 13 4) ?_ (by omega)
  rintro a2 rfl
  set a2 := (a.setv 12 (a.v 3)).setv 13 ((a.setv 12 (a.v 3)).v 4) with ha2
  have c2 : Cst a2 := c1.setv (by omega) _
  have k2 : Keep 20 a a2 :=
    ((Keep.rfl' 20 a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have a2_3 : a2.v 3 = hA x := by simp [ha2, Function.update_apply, p3]
  have a2_4 : a2.v 4 = hA y := by simp [ha2, Function.update_apply, p4]
  have a2_12 : a2.v 12 = hA x := by simp [ha2, Function.update_apply, p3]
  have a2_13 : a2.v 13 = hA y := by simp [ha2, Function.update_apply, p4]
  have a2_8 : a2.v 8 = sA di := by simp [ha2, Function.update_apply, hd]
  have a2_10 : a2.v 10 = sA df := by simp [ha2, Function.update_apply, hf]
  refine seqA' (k1 := 16 * lz u + 3) (k2 := 12 * lz u + 10)
    (skip_run c2 a2_3 a2_4 (u := u) (k2.h ▸ val.1)) ?_ (by omega)
  rintro a3 ⟨c3, k3, q3, q4⟩
  refine seqA' (k1 := 1) (k2 := 12 * lz u + 9) (mov_run c3 9 3) ?_ (by omega)
  rintro a4 rfl
  have c4 := c3.setv (d := 9) (by omega) (a3.v 3)
  refine seqA' (k1 := 1) (k2 := 12 * lz u + 8) (mov_run c4 11 4) ?_ (by omega)
  rintro a5 rfl
  have c5 := c4.setv (d := 11) (by omega) ((a3.setv 9 (a3.v 3)).v 4)
  refine seqA' (k1 := 1) (k2 := 12 * lz u + 7) (mov_run c5 3 12) ?_ (by omega)
  rintro a6 rfl
  have c6 := c5.setv (d := 3) (by omega) (((a3.setv 9 (a3.v 3)).setv 11
    ((a3.setv 9 (a3.v 3)).v 4)).v 12)
  refine seqA' (k1 := 1) (k2 := 12 * lz u + 6) (mov_run c6 4 13) ?_ (by omega)
  rintro a7 rfl
  set a7 := (((a3.setv 9 (a3.v 3)).setv 11 ((a3.setv 9 (a3.v 3)).v 4)).setv 3
    (((a3.setv 9 (a3.v 3)).setv 11 ((a3.setv 9 (a3.v 3)).v 4)).v 12)).setv 4
    ((((a3.setv 9 (a3.v 3)).setv 11 ((a3.setv 9 (a3.v 3)).v 4)).setv 3
    (((a3.setv 9 (a3.v 3)).setv 11 ((a3.setv 9 (a3.v 3)).v 4)).v 12)).v 13) with ha7
  have c7 : Cst a7 := c6.setv (by omega) _
  have k7 : Keep 20 a a7 := ((((k2.trans (k3.mono (by omega))).setv (d := 9) (by omega)
    (by omega) _).setv (d := 11) (by omega) (by omega) _).setv (d := 3) (by omega)
    (by omega) _).setv (d := 4) (by omega) (by omega) _
  have a7_3 : a7.v 3 = hA x := by
    simp [ha7, Function.update_apply, k3.v 12 (by omega), a2_12]
  have a7_4 : a7.v 4 = hA y := by
    simp [ha7, Function.update_apply, k3.v 13 (by omega), a2_13]
  have a7_9 : a7.v 9 = hA (x + u.ints.length) := by
    simp [ha7, Function.update_apply, q3]
  have a7_11 : a7.v 11 = hA (y + u.flds.length) := by
    simp [ha7, Function.update_apply, q4]
  have a7_8 : a7.v 8 = sA di := by
    simp [ha7, Function.update_apply, k3.v 8 (by omega), a2_8]
  have a7_10 : a7.v 10 = sA df := by
    simp [ha7, Function.update_apply, k3.v 10 (by omega), a2_10]
  refine seqA' (k1 := u.ints.length * 6 + 2) (k2 := u.flds.length * 6 + 2)
    (copyI_run u.ints a7 x di c7 a7_3 a7_9 a7_8 (k7.h ▸ val.1)) ?_ (by omega)
  rintro a8 ⟨c8, v8, p8, s8, h8, j8, fs8, fh8, fx8⟩
  refine (copyF_run u.flds a8 y df c8 ?_ ?_ ?_ (fh8 ▸ k7.fh ▸ val.2)).mono le_rfl ?_
  · rw [v8 4 (by omega) (by omega) (by omega), a7_4]
  · rw [v8 11 (by omega) (by omega) (by omega), a7_11]
  · rw [v8 10 (by omega) (by omega) (by omega), a7_10]
  rintro a9 ⟨c9, v9, p9, s9, h9, j9, fs9, fh9, fx9⟩
  refine ⟨c9, ?_, p9, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v9 8 (by omega) (by omega), p8]
  · intro i hi
    rw [v9 i (by omega) (by omega), v8 i (by omega) (by omega) (by omega), k7.v i hi]
  · rw [s9, s8, k7.s]
  · rw [fs9, fs8, k7.fs]
  · rw [h9, h8, k7.h]
  · rw [j9, j8, k7.j]
  · rw [fh9, fh8, k7.fh]
  · rw [fx9, fx8, k7.fx]

end RoundOptVSS.Supplement.DevLC
end

section
/-!
The simulator of a subroutine program: register `r` of the subroutine lives in register `4r+1`;
every write is journalled in the registers `4j+3`, and the cleanup zeroes the journal and the input.
Variables: `6` temporary, `16, 17` journal ends, `18` the constant `8`, `19` journal cursor.
-/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## The code -/

/-- The relocated register. -/
abbrev rg (r : ℕ) : ℕ := 4 * r + 1

def jI (r : ℕ) : List Instr :=
  [.iconst (4 * 6) (sA r), .istore (4 * 16) (4 * 6), .iadd (4 * 16) (4 * 16) (4 * 18)]
def jF (r : ℕ) : List Instr :=
  [.iconst (4 * 6) (sA r), .istore (4 * 17) (4 * 6), .iadd (4 * 17) (4 * 17) (4 * 18)]
def jIT : List Instr := [.istore (4 * 16) (4 * 6), .iadd (4 * 16) (4 * 16) (4 * 18)]
def jFT : List Instr := [.istore (4 * 17) (4 * 6), .iadd (4 * 17) (4 * 17) (4 * 18)]

/-- Variable `6 :=` the real address of the simulated address held in register `j`. -/
def trans (j here : ℕ) : List Instr :=
  [.iadd (4 * 6) (rg j) 0, .iblt (4 * 6) 0 (here + 6), .iadd (4 * 6) (4 * 6) (4 * 6),
    .iadd (4 * 6) (4 * 6) (4 * 6), .iadd (4 * 6) (4 * 6) 4, .iblt 0 4 (here + 7),
    .iconst (4 * 6) 1]

def simCode (ins : Instr) (tg : ℕ → ℕ) (fin here : ℕ) : List Instr :=
  match ins with
  | .fadd i j k => .fadd (rg i) (rg j) (rg k) :: jF i
  | .fsub i j k => .fsub (rg i) (rg j) (rg k) :: jF i
  | .fmul i j k => .fmul (rg i) (rg j) (rg k) :: jF i
  | .finv i j => .finv (rg i) (rg j) :: jF i
  | .fbz i l => [.fbz (rg i) (tg l)]
  | .fbsub i l => [.fbsub (rg i) (tg l)]
  | .fzero i => .fzero (rg i) :: jF i
  | .fone i => .fone (rg i) :: jF i
  | .fcopy i j => .fcopy (rg i) (rg j) :: jF i
  | .fload i j => trans j here ++ (.fload (rg i) (4 * 6) :: jF i)
  | .fstore i j => trans i here ++ (.fstore (4 * 6) (rg j) :: jFT)
  | .iconst i c => .iconst (rg i) c :: jI i
  | .iadd i j k => .iadd (rg i) (rg j) (rg k) :: jI i
  | .isub i j k => .isub (rg i) (rg j) (rg k) :: jI i
  | .iload i j => trans j here ++ (.iload (rg i) (4 * 6) :: jI i)
  | .istore i j => trans i here ++ (.istore (4 * 6) (rg j) :: jIT)
  | .iblt i j l => [.iblt (rg i) (rg j) (tg l)]
  | .halt => [.iblt 0 4 fin]

def simLen (ins : Instr) : ℕ := (simCode ins (fun _ => 0) 0 0).length

theorem simCode_len (ins : Instr) (tg : ℕ → ℕ) (fin here : ℕ) :
    (simCode ins tg fin here).length = simLen ins := by
  cases ins <;> rfl

def off (prog : Program) (k : ℕ) : ℕ := ((prog.take k).map simLen).sum

def simList (tg : ℕ → ℕ) (fin : ℕ) : Program → ℕ → List Instr
  | [], _ => []
  | ins :: rest, here =>
    simCode ins tg fin here ++ simList tg fin rest (here + simLen ins)

theorem simList_len (tg : ℕ → ℕ) (fin : ℕ) (prog : Program) (here : ℕ) :
    (simList tg fin prog here).length = (prog.map simLen).sum := by
  induction prog generalizing here with
  | nil => rfl
  | cons i p ih => simp [simList, simCode_len, ih]

def simBlk (prog : Program) : Blk where
  len := (prog.map simLen).sum
  code base := simList (fun l => base + off prog (min l prog.length))
    (base + (prog.map simLen).sum) prog base
  hlen _ := simList_len _ _ _ _

theorem has_simList (tg : ℕ → ℕ) (fin : ℕ) (P : Program) :
    ∀ (prog : Program) (here : ℕ), Has P here (simList tg fin prog here) →
      ∀ (k : ℕ) (hk : k < prog.length),
        Has P (here + off prog k) (simCode (prog[k]'hk) tg fin (here + off prog k)) := by
  intro prog
  induction prog with
  | nil => intro _ _ k hk; simp at hk
  | cons i p ih =>
    intro here h k hk
    obtain ⟨h1, h2⟩ := Has.append h
    rw [simCode_len] at h2
    cases k with
    | zero => simpa [off] using h1
    | succ k =>
      have := ih _ h2 k (by simpa using hk)
      have e : here + off (i :: p) (k + 1) = here + simLen i + off p k := by
        simp [off]; omega
      rw [e]
      simpa using this

theorem off_succ (prog : Program) (k : ℕ) (hk : k < prog.length) :
    off prog (k + 1) = off prog k + simLen (prog[k]'hk) := by
  unfold off
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp

theorem off_len (prog : Program) : off prog prog.length = (prog.map simLen).sum := by
  simp [off]

/-! ## Matching states and the journal -/

structure Jr (a : A 𝔼) (di df ni nf : ℕ) : Prop where
  c : Cst a
  v8 : a.v 8 = sA di
  v10 : a.v 10 = sA df
  v16 : a.v 16 = jA (2 * ni)
  v17 : a.v 17 = jA (2 * nf + 1)
  v18 : a.v 18 = 8
  is : ∀ k, a.s k ≠ 0 → k < di ∨ ∃ t < ni, a.j (2 * t) = sA k
  ia : ∀ t < ni, ∃ k, a.j (2 * t) = sA k
  fs : ∀ k, a.fs k ≠ 0 → k < df ∨ ∃ t < nf, a.j (2 * t + 1) = sA k
  fa : ∀ t < nf, ∃ k, a.j (2 * t + 1) = sA k

/-- What the simulator leaves alone. -/
structure Frm (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ 6 → i ≠ 16 → i ≠ 17 → a'.v i = a.v i
  h : a'.h = a.h
  fh : a'.fh = a.fh

theorem Frm.rfl' (a : A 𝔼) : Frm a a := ⟨fun _ _ _ _ => rfl, rfl, rfl⟩
theorem Frm.trans {a b c : A 𝔼} (x : Frm a b) (y : Frm b c) : Frm a c :=
  ⟨fun i p q r => (y.v i p q r).trans (x.v i p q r), y.h.trans x.h, y.fh.trans x.fh⟩

theorem jA_two (n : ℕ) : jA (2 * n) + 8 = jA (2 * (n + 1)) := by unfold jA; push_cast; ring
theorem jA_two1 (n : ℕ) : jA (2 * n + 1) + 8 = jA (2 * (n + 1) + 1) := by
  unfold jA; push_cast; ring

/-! ## Running one block -/

variable (𝔽) in
/-- From `pc` with memory `a` reach `pc'` with memory `a'` within `k` steps. -/
def Go (P : Program) (pc : ℕ) (a : A 𝔼) (pc' : ℕ) (a' : A 𝔼) (k : ℕ) : Prop :=
  Reach 𝔽 P (a.enc.st pc) (a'.enc.st pc') k

theorem Go.trans {P : Program} {p q r k l : ℕ} {a b c : A 𝔼} (x : Go 𝔽 P p a q b k)
    (y : Go 𝔽 P q b r c l) : Go 𝔽 P p a r c (k + l) := Reach.trans x y

theorem go_s {P : Program} {pc : ℕ} {i : Instr} {a a' : A 𝔼} (h : P[pc]? = some i)
    (hs : straight i = true) (he : eff i a.enc = a'.enc) : Go 𝔽 P pc a (pc + 1) a' 1 := by
  unfold Go
  rw [← he]
  exact reach_straight h hs

/-- Journal a constant integer register. -/
theorem go_jI {P : Program} {pc r : ℕ} {a : A 𝔼} {di df ni nf : ℕ} (h : Has P pc (jI r))
    (hj : Jr (𝔼 := 𝔼) { a with s := Function.update a.s r 0 } di df ni nf) :
    ∃ a', Go 𝔽 P pc a (pc + 3) a' 3 ∧ Jr a' di df (ni + 1) nf ∧ Frm a a' ∧ a'.s = a.s ∧
      a'.fs = a.fs := by
  have h0 := h.head
  have h1 := h.tail.head
  have h2 := h.tail.tail.head
  set a1 : A 𝔼 := a.setv 6 (sA r) with ha1
  have g0 : Go 𝔽 P pc a (pc + 1) a1 1 := go_s h0 rfl (e_vconst a 6 _)
  have e16 : a1.v 16 = jA (2 * ni) := by
    simp [ha1, Function.update_apply]; exact hj.v16
  set a2 : A 𝔼 := { a1 with j := Function.update a1.j (2 * ni) (sA r) } with ha2
  have g1 : Go 𝔽 P (pc + 1) a1 (pc + 1 + 1) a2 1 := by
    refine go_s h1 rfl ?_
    rw [e_jstore a1 16 6 e16]
    simp [ha2, ha1]
  set a3 : A 𝔼 := a2.setv 16 (jA (2 * (ni + 1))) with ha3
  have g2 : Go 𝔽 P (pc + 1 + 1) a2 (pc + 1 + 1 + 1) a3 1 := by
    refine go_s h2 rfl ?_
    rw [e_vadd]
    have e18 : a.v 18 = 8 := hj.v18
    have e16' : a.v 16 = jA (2 * ni) := hj.v16
    simp [ha3, ha2, ha1, Function.update_apply, e16', e18, jA_two]
  have hv : ∀ i, i ≠ 6 → i ≠ 16 → a3.v i = a.v i := by
    intro i e1 e2
    simp [ha3, ha2, ha1, Function.update_apply, e1, e2]
  have hjj : ∀ q, q ≠ 2 * ni → a3.j q = a.j q := by
    intro q hq
    simp [ha3, ha2, ha1, Function.update_apply, hq]
  have hjn : a3.j (2 * ni) = sA r := by simp [ha3, ha2]
  refine ⟨a3, (g0.trans (g1.trans g2)), ?_, ⟨fun i e1 e2 _ => hv i e1 e2, rfl, rfl⟩, rfl, rfl⟩
  refine ⟨⟨(hv 0 (by omega) (by omega)).trans hj.c.z, (hv 1 (by omega) (by omega)).trans hj.c.o,
    (hv 2 (by omega) (by omega)).trans hj.c.f⟩, (hv 8 (by omega) (by omega)).trans hj.v8,
    (hv 10 (by omega) (by omega)).trans hj.v10, by simp [ha3],
    (hv 17 (by omega) (by omega)).trans hj.v17, (hv 18 (by omega) (by omega)).trans hj.v18,
    ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkr : k = r
    · exact Or.inr ⟨ni, by omega, hkr ▸ hjn⟩
    have : ({ a with s := Function.update a.s r 0 } : A 𝔼).s k ≠ 0 := by
      show Function.update a.s r 0 k ≠ 0
      rw [Function.update_of_ne hkr]; exact hk
    rcases hj.is k this with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, by omega, (hjj _ (by omega)).trans e⟩
  · intro t ht
    by_cases htn : t = ni
    · exact ⟨r, htn ▸ hjn⟩
    obtain ⟨k, e⟩ := hj.ia t (by omega)
    exact ⟨k, (hjj _ (by omega)).trans e⟩
  · intro k hk
    rcases hj.fs k hk with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, (hjj _ (by omega)).trans e⟩
  · intro t ht
    obtain ⟨k, e⟩ := hj.fa t ht
    exact ⟨k, (hjj _ (by omega)).trans e⟩

/-- Journal a constant field register. -/
theorem go_jF {P : Program} {pc r : ℕ} {a : A 𝔼} {di df ni nf : ℕ} (h : Has P pc (jF r))
    (hj : Jr (𝔼 := 𝔼) { a with fs := Function.update a.fs r 0 } di df ni nf) :
    ∃ a', Go 𝔽 P pc a (pc + 3) a' 3 ∧ Jr a' di df ni (nf + 1) ∧ Frm a a' ∧ a'.s = a.s ∧
      a'.fs = a.fs := by
  have h0 := h.head
  have h1 := h.tail.head
  have h2 := h.tail.tail.head
  set a1 : A 𝔼 := a.setv 6 (sA r) with ha1
  have g0 : Go 𝔽 P pc a (pc + 1) a1 1 := go_s h0 rfl (e_vconst a 6 _)
  have e17 : a1.v 17 = jA (2 * nf + 1) := by
    simp [ha1, Function.update_apply]; exact hj.v17
  set a2 : A 𝔼 := { a1 with j := Function.update a1.j (2 * nf + 1) (sA r) } with ha2
  have g1 : Go 𝔽 P (pc + 1) a1 (pc + 1 + 1) a2 1 := by
    refine go_s h1 rfl ?_
    rw [e_jstore a1 17 6 e17]
    simp [ha2, ha1]
  set a3 : A 𝔼 := a2.setv 17 (jA (2 * (nf + 1) + 1)) with ha3
  have g2 : Go 𝔽 P (pc + 1 + 1) a2 (pc + 1 + 1 + 1) a3 1 := by
    refine go_s h2 rfl ?_
    rw [e_vadd]
    have e18 : a.v 18 = 8 := hj.v18
    have e17' : a.v 17 = jA (2 * nf + 1) := hj.v17
    simp [ha3, ha2, ha1, Function.update_apply, e17', e18, jA_two1]
  have hv : ∀ i, i ≠ 6 → i ≠ 17 → a3.v i = a.v i := by
    intro i e1 e2
    simp [ha3, ha2, ha1, Function.update_apply, e1, e2]
  have hjj : ∀ q, q ≠ 2 * nf + 1 → a3.j q = a.j q := by
    intro q hq
    simp [ha3, ha2, ha1, Function.update_apply, hq]
  have hjn : a3.j (2 * nf + 1) = sA r := by simp [ha3, ha2]
  refine ⟨a3, (g0.trans (g1.trans g2)), ?_, ⟨fun i e1 _ e3 => hv i e1 e3, rfl, rfl⟩, rfl, rfl⟩
  refine ⟨⟨(hv 0 (by omega) (by omega)).trans hj.c.z, (hv 1 (by omega) (by omega)).trans hj.c.o,
    (hv 2 (by omega) (by omega)).trans hj.c.f⟩, (hv 8 (by omega) (by omega)).trans hj.v8,
    (hv 10 (by omega) (by omega)).trans hj.v10,
    (hv 16 (by omega) (by omega)).trans hj.v16, by simp [ha3],
    (hv 18 (by omega) (by omega)).trans hj.v18, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases hj.is k hk with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, (hjj _ (by omega)).trans e⟩
  · intro t ht
    obtain ⟨k, e⟩ := hj.ia t ht
    exact ⟨k, (hjj _ (by omega)).trans e⟩
  · intro k hk
    by_cases hkr : k = r
    · exact Or.inr ⟨nf, by omega, hkr ▸ hjn⟩
    have : ({ a with fs := Function.update a.fs r 0 } : A 𝔼).fs k ≠ 0 := by
      show Function.update a.fs r 0 k ≠ 0
      rw [Function.update_of_ne hkr]; exact hk
    rcases hj.fs k this with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, by omega, (hjj _ (by omega)).trans e⟩
  · intro t ht
    by_cases htn : t = nf
    · exact ⟨r, htn ▸ hjn⟩
    obtain ⟨k, e⟩ := hj.fa t (by omega)
    exact ⟨k, (hjj _ (by omega)).trans e⟩

theorem setv_setv (a : A 𝔼) (d : ℕ) (x y : ℤ) : (a.setv d x).setv d y = a.setv d y := by
  simp [A.setv, Function.update_idem]

/-- Translate the address held in simulated register `j`. -/
theorem go_trans {P : Program} {pc j : ℕ} {a : A 𝔼} (hc : Cst a) (h : Has P pc (trans j pc)) :
    ∃ k ≤ 7, Go 𝔽 P pc a (pc + 7) (a.setv 6 (sA (a.s j).toNat)) k := by
  have h0 := h.head
  have h1 := h.tail.head
  have h2 := h.tail.tail.head
  have h3 := h.tail.tail.tail.head
  have h4 := h.tail.tail.tail.tail.head
  have h5 := h.tail.tail.tail.tail.tail.head
  have h6 := h.tail.tail.tail.tail.tail.tail.head
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5 h6
  set z := a.s j with hz
  have g0 : Go 𝔽 P pc a (pc + 1) (a.setv 6 z) 1 := by
    refine go_s h0 rfl ?_
    have : a.enc.ir 0 = 0 := by
      have := enc_ir0 a 0
      simpa [hc.z] using this
    have e1 : a.enc.ir (rg j) = z := weave1 a.v a.s a.h a.j j
    simp only [eff, e1, this, add_zero]
    simp only [A.enc, upd_weave0]
  have c1 : Cst (a.setv 6 z) := hc.setv (by omega) _
  have i6 : (a.setv 6 z).enc.ir (4 * 6) = z := by rw [enc_ir0]; simp
  have i0 : (a.setv 6 z).enc.ir 0 = 0 := by
    have := enc_ir0 (a.setv 6 z) 0
    rw [c1.z] at this
    simpa using this
  have g1 := reach_iblt (𝔽 := 𝔽) (m := (a.setv 6 z).enc) h1
  rw [i6, i0] at g1
  by_cases hneg : z < 0
  · rw [if_pos hneg] at g1
    have e : z.toNat = 0 := by omega
    have g6 : Go 𝔽 P (pc + 6) (a.setv 6 z) (pc + 6 + 1) (a.setv 6 (sA z.toNat)) 1 := by
      refine go_s h6 rfl ?_
      rw [e_vconst, setv_setv]
      simp [e, sA]
    exact ⟨3, by omega, g0.trans (Go.trans g1 g6)⟩
  · rw [if_neg hneg] at g1
    have g2 : Go 𝔽 P (pc + 2) (a.setv 6 z) (pc + 3) (a.setv 6 (z + z)) 1 := by
      refine go_s h2 rfl ?_
      rw [e_vadd, setv_setv]
      simp
    have g3 : Go 𝔽 P (pc + 3) (a.setv 6 (z + z)) (pc + 4) (a.setv 6 (z + z + (z + z))) 1 := by
      refine go_s h3 rfl ?_
      rw [e_vadd, setv_setv]
      simp
    have g4 : Go 𝔽 P (pc + 4) (a.setv 6 (z + z + (z + z))) (pc + 5)
        (a.setv 6 (sA z.toNat)) 1 := by
      refine go_s h4 rfl ?_
      have c3 : Cst (a.setv 6 (z + z + (z + z))) := hc.setv (by omega) _
      have i4 : (a.setv 6 (z + z + (z + z))).enc.ir 4 = 1 := by
        have := enc_ir0 (a.setv 6 (z + z + (z + z))) 1
        rw [c3.o] at this
        simpa using this
      have i6' : (a.setv 6 (z + z + (z + z))).enc.ir (4 * 6) = z + z + (z + z) := by
        rw [enc_ir0]; simp
      have es : sA z.toNat = z + z + (z + z) + 1 := by
        unfold sA; push_cast; omega
      simp only [eff, i4, i6']
      simp only [A.enc, upd_weave0, es, Function.update_idem]
    have i0' : (a.setv 6 (sA z.toNat)).enc.ir 0 < (a.setv 6 (sA z.toNat)).enc.ir 4 :=
      (Cst.setv hc (d := 6) (by omega) _).zo
    have g5 : Go 𝔽 P (pc + 5) (a.setv 6 (sA z.toNat)) (pc + 7) (a.setv 6 (sA z.toNat)) 1 :=
      reach_jlt h5 i0'
    exact ⟨6, by omega, g0.trans (Go.trans g1 (g2.trans (g3.trans (g4.trans g5))))⟩

/-! ## One simulated instruction -/

theorem enc_irg (a : A 𝔼) (r : ℕ) : a.enc.ir (rg r) = a.s r := weave1 _ _ _ _ _
theorem enc_frg (a : A 𝔼) (r : ℕ) : a.enc.fr (rg r) = a.fs r := weave1 _ _ _ _ _

theorem upd_frg (a : A 𝔼) (r : ℕ) (x : 𝔼) :
    (⟨Function.update a.enc.fr (rg r) x, a.enc.ir⟩ : Mem 𝔼)
      = ({ a with fs := Function.update a.fs r x } : A 𝔼).enc := by
  simp only [A.enc, rg, upd_weave1]

theorem upd_irg (a : A 𝔼) (r : ℕ) (x : ℤ) :
    (⟨a.enc.fr, Function.update a.enc.ir (rg r) x⟩ : Mem 𝔼)
      = ({ a with s := Function.update a.s r x } : A 𝔼).enc := by
  simp only [A.enc, rg, upd_weave1]

theorem Jr.sets {a : A 𝔼} {di df ni nf : ℕ} (hj : Jr a di df ni nf) (r : ℕ) (x : ℤ) :
    Jr (𝔼 := 𝔼) { ({ a with s := Function.update a.s r x } : A 𝔼) with
      s := Function.update (Function.update a.s r x) r 0 } di df ni nf := by
  refine ⟨⟨hj.c.z, hj.c.o, hj.c.f⟩, hj.v8, hj.v10, hj.v16, hj.v17, hj.v18, ?_, hj.ia, hj.fs, hj.fa⟩
  intro k hk
  change Function.update (Function.update a.s r x) r 0 k ≠ 0 at hk
  rw [Function.update_idem] at hk
  by_cases h : k = r
  · rw [h, Function.update_self] at hk; exact absurd rfl hk
  · rw [Function.update_of_ne h] at hk
    exact hj.is k hk

theorem Jr.setfs {a : A 𝔼} {di df ni nf : ℕ} (hj : Jr a di df ni nf) (r : ℕ) (x : 𝔼) :
    Jr (𝔼 := 𝔼) { ({ a with fs := Function.update a.fs r x } : A 𝔼) with
      fs := Function.update (Function.update a.fs r x) r 0 } di df ni nf := by
  refine ⟨⟨hj.c.z, hj.c.o, hj.c.f⟩, hj.v8, hj.v10, hj.v16, hj.v17, hj.v18, hj.is, hj.ia, ?_, hj.fa⟩
  intro k hk
  change Function.update (Function.update a.fs r x) r 0 k ≠ 0 at hk
  rw [Function.update_idem] at hk
  by_cases h : k = r
  · rw [h, Function.update_self] at hk; exact absurd rfl hk
  · rw [Function.update_of_ne h] at hk
    exact hj.fs k hk

theorem Jr.setv6 {a : A 𝔼} {di df ni nf : ℕ} (hj : Jr a di df ni nf) (z : ℤ) :
    Jr (a.setv 6 z) di df ni nf := by
  have e : ∀ i, i ≠ 6 → (a.setv 6 z).v i = a.v i := fun i h => Function.update_of_ne h _ _
  exact ⟨hj.c.setv (by omega) _, (e 8 (by omega)).trans hj.v8, (e 10 (by omega)).trans hj.v10,
    (e 16 (by omega)).trans hj.v16, (e 17 (by omega)).trans hj.v17,
    (e 18 (by omega)).trans hj.v18, hj.is, hj.ia, hj.fs, hj.fa⟩

/-- The conclusion of one simulated step. -/
def StepOK (𝔽 : Type) {𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼] (P : Program) (pc pc' : ℕ)
    (a : A 𝔼) (s' : ℕ → ℤ) (f' : ℕ → 𝔼) (di df ni nf : ℕ) : Prop :=
  ∃ a' ni' nf', ∃ k ≤ 11, Go 𝔽 P pc a pc' a' k ∧ Jr a' di df ni' nf' ∧ ni' ≤ ni + 1 ∧
    nf' ≤ nf + 1 ∧ Frm a a' ∧ a'.s = s' ∧ a'.fs = f'

theorem stepF {P : Program} {pc r : ℕ} {i : Instr} {a : A 𝔼} {x : 𝔼} {di df ni nf : ℕ}
    (hj : Jr a di df ni nf) (h : Has P pc (i :: jF r)) (hs : straight i = true)
    (he : eff i a.enc = ({ a with fs := Function.update a.fs r x } : A 𝔼).enc) :
    StepOK 𝔽 P pc (pc + 4) a a.s (Function.update a.fs r x) di df ni nf := by
  have g0 : Go 𝔽 P pc a (pc + 1) _ 1 := go_s h.head hs he
  obtain ⟨a', g, j, f, es, ef⟩ := go_jF (𝔽 := 𝔽) h.tail (hj.setfs r x)
  refine ⟨a', ni, nf + 1, 4, by omega, g0.trans g, j, by omega, le_rfl, ?_, es, ef⟩
  exact ⟨f.v, f.h, f.fh⟩

theorem stepI {P : Program} {pc r : ℕ} {i : Instr} {a : A 𝔼} {x : ℤ} {di df ni nf : ℕ}
    (hj : Jr a di df ni nf) (h : Has P pc (i :: jI r)) (hs : straight i = true)
    (he : eff i a.enc = ({ a with s := Function.update a.s r x } : A 𝔼).enc) :
    StepOK 𝔽 P pc (pc + 4) a (Function.update a.s r x) a.fs di df ni nf := by
  have g0 : Go 𝔽 P pc a (pc + 1) _ 1 := go_s h.head hs he
  obtain ⟨a', g, j, f, es, ef⟩ := go_jI (𝔽 := 𝔽) h.tail (hj.sets r x)
  refine ⟨a', ni + 1, nf, 4, by omega, g0.trans g, j, le_rfl, by omega, ?_, es, ef⟩
  exact ⟨f.v, f.h, f.fh⟩

theorem stepJump {P : Program} {pc pc' ni nf di df : ℕ} {a : A 𝔼}
    (hj : Jr a di df ni nf) (g : Reach 𝔽 P (a.enc.st pc) (a.enc.st pc') 1) :
    StepOK 𝔽 P pc pc' a a.s a.fs di df ni nf :=
  ⟨a, ni, nf, 1, by omega, g, hj, by omega, by omega, Frm.rfl' a, rfl, rfl⟩

open Classical in
/-- One simulated step: from the block of `σ.pc` to the block of the next program counter. -/
theorem sim_step {P : Program} (prog : Program) (tg : ℕ → ℕ) (fin here di df ni nf : ℕ)
    (a : A 𝔼) (σ : MState 𝔼) (ins : Instr) (hins : σ.instr prog = ins)
    (hh : ins.isHalt = false) (hj : Jr a di df ni nf) (es : a.s = σ.ir) (ef : a.fs = σ.fr)
    (hcode : Has P here (simCode ins tg fin here)) (htg : tg (σ.pc + 1) = here + simLen ins) :
    StepOK 𝔽 P here (tg (mstep 𝔽 prog σ).pc) a (mstep 𝔽 prog σ).ir (mstep 𝔽 prog σ).fr
      di df ni nf := by
  have hms : ∀ (p : MState 𝔼 → Prop), p (mstep 𝔽 prog σ) → p (mstep 𝔽 prog σ) := fun _ h => h
  unfold mstep
  rw [hins]
  cases ins with
  | halt => simp [Instr.isHalt] at hh
  | fadd i j k =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, enc_frg, upd_frg]
  | fsub i j k =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, enc_frg, upd_frg]
  | fmul i j k =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, enc_frg, upd_frg]
  | finv i j =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, enc_frg, upd_frg]
  | fzero i =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, upd_frg]
  | fone i =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, upd_frg]
  | fcopy i j =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepF (r := i) hj hcode rfl ?_
    simp only [eff, enc_frg, upd_frg]
  | iconst i c =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepI (r := i) hj hcode rfl ?_
    simp only [eff, upd_irg]
  | iadd i j k =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepI (r := i) hj hcode rfl ?_
    simp only [eff, enc_irg, upd_irg]
  | isub i j k =>
    dsimp only
    rw [htg, ← es, ← ef]
    refine stepI (r := i) hj hcode rfl ?_
    simp only [eff, enc_irg, upd_irg]
  | fbz i l =>
    dsimp only
    rw [← es, ← ef]
    refine stepJump hj ?_
    have h0 := hcode.head
    have : mstep 𝔽 P (a.enc.st here) = a.enc.st (if a.fs i = 0 then tg l else here + 1) := by
      have hi : (a.enc.st here).instr P = .fbz (rg i) (tg l) := instr_of h0
      unfold mstep
      rw [hi]
      show (⟨_, _, _⟩ : MState 𝔼) = _
      simp only [Mem.st, enc_frg]
    have e : (if a.fs i = 0 then tg l else here + 1)
        = tg (if a.fs i = 0 then l else σ.pc + 1) := by
      split
      · rfl
      · rw [htg]; rfl
    rw [e] at this
    rw [← this]
    exact Reach.one (i := .fbz (rg i) (tg l)) h0 rfl
  | fbsub i l =>
    classical
    dsimp only
    rw [← es, ← ef]
    refine stepJump hj ?_
    have h0 := hcode.head
    have : mstep 𝔽 P (a.enc.st here)
        = a.enc.st (if a.fs i ∈ Set.range (algebraMap 𝔽 𝔼) then tg l else here + 1) := by
      have hi : (a.enc.st here).instr P = .fbsub (rg i) (tg l) := instr_of h0
      unfold mstep
      rw [hi]
      show (⟨_, _, _⟩ : MState 𝔼) = _
      simp only [Mem.st, enc_frg]
    have e : (if a.fs i ∈ Set.range (algebraMap 𝔽 𝔼) then tg l else here + 1)
        = tg (if a.fs i ∈ Set.range (algebraMap 𝔽 𝔼) then l else σ.pc + 1) := by
      split
      · rfl
      · rw [htg]; rfl
    rw [e] at this
    rw [← this]
    exact Reach.one (i := .fbsub (rg i) (tg l)) h0 rfl
  | iblt i j l =>
    dsimp only
    rw [← es, ← ef]
    refine stepJump hj ?_
    have h0 := hcode.head
    have := reach_iblt (𝔽 := 𝔽) (m := a.enc) h0
    simp only [enc_irg] at this
    have e : (if a.s i < a.s j then tg l else here + 1)
        = tg (if a.s i < a.s j then l else σ.pc + 1) := by
      split
      · rfl
      · rw [htg]; rfl
    rwa [e] at this
  | fload i j =>
    dsimp only
    rw [htg, ← es, ← ef]
    obtain ⟨hc1, hc2⟩ := Has.append hcode
    obtain ⟨k, hk, g⟩ := go_trans (𝔽 := 𝔽) hj.c hc1
    set a1 := a.setv 6 (sA (a.s j).toNat) with ha1
    have g0 : Go 𝔽 P (here + 7) a1 (here + 7 + 1)
        ({ a1 with fs := Function.update a1.fs i (a1.fs (a.s j).toNat) } : A 𝔼) 1 := by
      refine go_s hc2.head rfl ?_
      have i6 : a1.enc.ir (4 * 6) = sA (a.s j).toNat := by rw [enc_ir0]; simp [ha1]
      have e : a1.enc.fr (4 * (a.s j).toNat + 1) = a1.fs (a.s j).toNat := enc_frg _ _
      simp only [eff, i6, sA_nat, e, upd_frg]
    obtain ⟨a', g1, jj, f, es', ef'⟩ := go_jF (𝔽 := 𝔽) hc2.tail
      ((hj.setv6 _).setfs i (a1.fs (a.s j).toNat))
    refine ⟨a', ni, nf + 1, _, ?_, g.trans (g0.trans g1), jj, by omega, le_rfl, ?_, es', ef'⟩
    · omega
    · refine ⟨fun q q1 q2 q3 => (f.v q q1 q2 q3).trans ?_, f.h, f.fh⟩
      exact Function.update_of_ne q1 _ _
  | iload i j =>
    dsimp only
    rw [htg, ← es, ← ef]
    obtain ⟨hc1, hc2⟩ := Has.append hcode
    obtain ⟨k, hk, g⟩ := go_trans (𝔽 := 𝔽) hj.c hc1
    set a1 := a.setv 6 (sA (a.s j).toNat) with ha1
    have g0 : Go 𝔽 P (here + 7) a1 (here + 7 + 1)
        ({ a1 with s := Function.update a1.s i (a1.s (a.s j).toNat) } : A 𝔼) 1 := by
      refine go_s hc2.head rfl ?_
      have i6 : a1.enc.ir (4 * 6) = sA (a.s j).toNat := by rw [enc_ir0]; simp [ha1]
      have e : a1.enc.ir (4 * (a.s j).toNat + 1) = a1.s (a.s j).toNat := enc_irg _ _
      simp only [eff, i6, sA_nat, e, upd_irg]
    obtain ⟨a', g1, jj, f, es', ef'⟩ := go_jI (𝔽 := 𝔽) hc2.tail
      ((hj.setv6 _).sets i (a1.s (a.s j).toNat))
    refine ⟨a', ni + 1, nf, _, ?_, g.trans (g0.trans g1), jj, le_rfl, by omega, ?_, es', ef'⟩
    · omega
    · refine ⟨fun q q1 q2 q3 => (f.v q q1 q2 q3).trans ?_, f.h, f.fh⟩
      exact Function.update_of_ne q1 _ _
  | fstore i j =>
    dsimp only
    rw [htg, ← es, ← ef]
    obtain ⟨hc1, hc2⟩ := Has.append hcode
    obtain ⟨k, hk, g⟩ := go_trans (𝔽 := 𝔽) hj.c hc1
    set d := (a.s i).toNat with hd
    set a1 := a.setv 6 (sA d) with ha1
    set a2 : A 𝔼 := { a1 with fs := Function.update a1.fs d (a.fs j) } with ha2
    have g0 : Go 𝔽 P (here + 7) a1 (here + 7 + 1) a2 1 := by
      refine go_s hc2.head rfl ?_
      have i6 : a1.enc.ir (4 * 6) = sA d := by rw [enc_ir0]; simp [ha1]
      have e : a1.enc.fr (rg j) = a.fs j := enc_frg _ _
      simp only [eff, i6, sA_nat, e]
      exact upd_frg a1 d (a.fs j)
    -- journal the address held in variable 6
    have h1 := hc2.tail.head
    have h2 := hc2.tail.tail.head
    have j1 := hj.setv6 (sA d)
    have e17 : a2.v 17 = jA (2 * nf + 1) := j1.v17
    set a3 : A 𝔼 := { a2 with j := Function.update a2.j (2 * nf + 1) (sA d) } with ha3
    have g1 : Go 𝔽 P (here + 7 + 1) a2 (here + 7 + 1 + 1) a3 1 := by
      refine go_s h1 rfl ?_
      rw [e_jstore a2 17 6 e17]
      have : a2.v 6 = sA d := by simp [ha2, ha1]
      rw [this]
    set a4 : A 𝔼 := a3.setv 17 (jA (2 * (nf + 1) + 1)) with ha4
    have g2 : Go 𝔽 P (here + 7 + 1 + 1) a3 (here + 7 + 1 + 1 + 1) a4 1 := by
      refine go_s h2 rfl ?_
      rw [e_vadd]
      have e18 : a3.v 18 = 8 := j1.v18
      have e17' : a3.v 17 = jA (2 * nf + 1) := e17
      rw [e17', e18, jA_two1]
    have hv : ∀ q, q ≠ 6 → q ≠ 17 → a4.v q = a.v q := by
      intro q q1 q2
      show Function.update (Function.update a.v 6 (sA d)) 17 _ q = a.v q
      rw [Function.update_of_ne q2, Function.update_of_ne q1]
    have hjj : ∀ q, q ≠ 2 * nf + 1 → a4.j q = a.j q := fun q h => Function.update_of_ne h _ _
    have hjn : a4.j (2 * nf + 1) = sA d := Function.update_self _ _ _
    refine ⟨a4, ni, nf + 1, _, ?_, g.trans (g0.trans (g1.trans g2)), ?_, by omega, le_rfl,
      ⟨fun q q1 _ q3 => hv q q1 q3, rfl, rfl⟩, rfl, rfl⟩
    · omega
    refine ⟨⟨(hv 0 (by omega) (by omega)).trans hj.c.z, (hv 1 (by omega) (by omega)).trans hj.c.o,
      (hv 2 (by omega) (by omega)).trans hj.c.f⟩, (hv 8 (by omega) (by omega)).trans hj.v8,
      (hv 10 (by omega) (by omega)).trans hj.v10, (hv 16 (by omega) (by omega)).trans hj.v16,
      by simp [ha4], (hv 18 (by omega) (by omega)).trans hj.v18, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases hj.is q hq with h | ⟨t, ht, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, (hjj _ (by omega)).trans e⟩
    · intro t ht
      obtain ⟨q, e⟩ := hj.ia t ht
      exact ⟨q, (hjj _ (by omega)).trans e⟩
    · intro q hq
      by_cases hqd : q = d
      · exact Or.inr ⟨nf, by omega, hqd ▸ hjn⟩
      have : a.fs q ≠ 0 := by
        change Function.update a.fs d (a.fs j) q ≠ 0 at hq
        rwa [Function.update_of_ne hqd] at hq
      rcases hj.fs q this with h | ⟨t, ht, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, (hjj _ (by omega)).trans e⟩
    · intro t ht
      by_cases htn : t = nf
      · exact ⟨d, htn ▸ hjn⟩
      obtain ⟨q, e⟩ := hj.fa t (by omega)
      exact ⟨q, (hjj _ (by omega)).trans e⟩
  | istore i j =>
    dsimp only
    rw [htg, ← es, ← ef]
    obtain ⟨hc1, hc2⟩ := Has.append hcode
    obtain ⟨k, hk, g⟩ := go_trans (𝔽 := 𝔽) hj.c hc1
    set d := (a.s i).toNat with hd
    set a1 := a.setv 6 (sA d) with ha1
    set a2 : A 𝔼 := { a1 with s := Function.update a1.s d (a.s j) } with ha2
    have g0 : Go 𝔽 P (here + 7) a1 (here + 7 + 1) a2 1 := by
      refine go_s hc2.head rfl ?_
      have i6 : a1.enc.ir (4 * 6) = sA d := by rw [enc_ir0]; simp [ha1]
      have e : a1.enc.ir (rg j) = a.s j := enc_irg _ _
      simp only [eff, i6, sA_nat, e]
      exact upd_irg a1 d (a.s j)
    have h1 := hc2.tail.head
    have h2 := hc2.tail.tail.head
    have j1 := hj.setv6 (sA d)
    have e16 : a2.v 16 = jA (2 * ni) := j1.v16
    set a3 : A 𝔼 := { a2 with j := Function.update a2.j (2 * ni) (sA d) } with ha3
    have g1 : Go 𝔽 P (here + 7 + 1) a2 (here + 7 + 1 + 1) a3 1 := by
      refine go_s h1 rfl ?_
      rw [e_jstore a2 16 6 e16]
      have : a2.v 6 = sA d := by simp [ha2, ha1]
      rw [this]
    set a4 : A 𝔼 := a3.setv 16 (jA (2 * (ni + 1))) with ha4
    have g2 : Go 𝔽 P (here + 7 + 1 + 1) a3 (here + 7 + 1 + 1 + 1) a4 1 := by
      refine go_s h2 rfl ?_
      rw [e_vadd]
      have e18 : a3.v 18 = 8 := j1.v18
      have e16' : a3.v 16 = jA (2 * ni) := e16
      rw [e16', e18, jA_two]
    have hv : ∀ q, q ≠ 6 → q ≠ 16 → a4.v q = a.v q := by
      intro q q1 q2
      show Function.update (Function.update a.v 6 (sA d)) 16 _ q = a.v q
      rw [Function.update_of_ne q2, Function.update_of_ne q1]
    have hjj : ∀ q, q ≠ 2 * ni → a4.j q = a.j q := fun q h => Function.update_of_ne h _ _
    have hjn : a4.j (2 * ni) = sA d := Function.update_self _ _ _
    refine ⟨a4, ni + 1, nf, _, ?_, g.trans (g0.trans (g1.trans g2)), ?_, le_rfl, by omega,
      ⟨fun q q1 q2 _ => hv q q1 q2, rfl, rfl⟩, rfl, rfl⟩
    · omega
    refine ⟨⟨(hv 0 (by omega) (by omega)).trans hj.c.z, (hv 1 (by omega) (by omega)).trans hj.c.o,
      (hv 2 (by omega) (by omega)).trans hj.c.f⟩, (hv 8 (by omega) (by omega)).trans hj.v8,
      (hv 10 (by omega) (by omega)).trans hj.v10, by simp [ha4],
      (hv 17 (by omega) (by omega)).trans hj.v17, (hv 18 (by omega) (by omega)).trans hj.v18,
      ?_, ?_, ?_, ?_⟩
    · intro q hq
      by_cases hqd : q = d
      · exact Or.inr ⟨ni, by omega, hqd ▸ hjn⟩
      have : a.s q ≠ 0 := by
        change Function.update a.s d (a.s j) q ≠ 0 at hq
        rwa [Function.update_of_ne hqd] at hq
      rcases hj.is q this with h | ⟨t, ht, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, (hjj _ (by omega)).trans e⟩
    · intro t ht
      by_cases htn : t = ni
      · exact ⟨d, htn ▸ hjn⟩
      obtain ⟨q, e⟩ := hj.ia t (by omega)
      exact ⟨q, (hjj _ (by omega)).trans e⟩
    · intro q hq
      rcases hj.fs q hq with h | ⟨t, ht, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, (hjj _ (by omega)).trans e⟩
    · intro t ht
      obtain ⟨q, e⟩ := hj.fa t ht
      exact ⟨q, (hjj _ (by omega)).trans e⟩

/-! ## The whole subroutine -/

theorem sim_run (prog : Program) (T : ℕ) :
    ∀ (σ : MState 𝔼) (a : A 𝔼) (di df ni nf : ℕ), Jr a di df ni nf → a.s = σ.ir → a.fs = σ.fr →
      ((mrun 𝔽 prog T σ).instr prog).isHalt = true →
      ∀ (P : Program) (base : ℕ), Has P base ((simBlk prog).code base) →
      ∃ a' ni' nf', ∃ k ≤ 11 * T + 1,
        Go 𝔽 P (base + off prog (min σ.pc prog.length)) a (base + (simBlk prog).len) a' k ∧
        Jr a' di df ni' nf' ∧ ni' ≤ ni + T ∧ nf' ≤ nf + T ∧ Frm a a' ∧
        a'.s = (mrun 𝔽 prog T σ).ir ∧ a'.fs = (mrun 𝔽 prog T σ).fr := by
  induction T with
  | zero =>
    intro σ a di df ni nf hj es ef hh P base hP
    have hh' : (σ.instr prog).isHalt = true := hh
    by_cases hpc : σ.pc < prog.length
    · have hmin : min σ.pc prog.length = σ.pc := by omega
      have hins : σ.instr prog = prog[σ.pc] := by
        rw [MState.instr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc]; rfl
      have hhalt : prog[σ.pc] = .halt := by
        rw [hins] at hh'
        revert hh'
        cases prog[σ.pc] <;> simp [Instr.isHalt]
      have hc := has_simList _ _ P prog base hP σ.pc hpc
      rw [hhalt] at hc
      refine ⟨a, ni, nf, 1, le_rfl, ?_, hj, by omega, by omega, Frm.rfl' a, es, ef⟩
      rw [hmin]
      exact reach_jlt hc.head hj.c.zo
    · have hmin : min σ.pc prog.length = prog.length := by omega
      refine ⟨a, ni, nf, 0, by omega, ?_, hj, by omega, by omega, Frm.rfl' a, es, ef⟩
      rw [hmin, off_len]
      exact Reach.refl _ _ _
  | succ T ih =>
    intro σ a di df ni nf hj es ef hh P base hP
    by_cases hsh : (σ.instr prog).isHalt = true
    · have e : mrun 𝔽 prog (T + 1) σ = mrun 𝔽 prog T σ := by
        rw [mrun_halt prog σ hsh, mrun_halt prog σ hsh]
      rw [e] at hh ⊢
      obtain ⟨a', ni', nf', k, hk, g, j, h1, h2, f, r1, r2⟩ :=
        ih σ a di df ni nf hj es ef hh P base hP
      exact ⟨a', ni', nf', k, by omega, g, j, by omega, by omega, f, r1, r2⟩
    · have hsh' : (σ.instr prog).isHalt = false := by simpa using hsh
      have hpc : σ.pc < prog.length := by
        by_contra hc
        apply hsh
        rw [MState.instr, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      have hmin : min σ.pc prog.length = σ.pc := by omega
      have hins : σ.instr prog = prog[σ.pc] := by
        rw [MState.instr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc]; rfl
      have e : mrun 𝔽 prog (T + 1) σ = mrun 𝔽 prog T (mstep 𝔽 prog σ) := by
        rw [mrun, if_neg hsh]
      rw [e] at hh ⊢
      have hc := has_simList _ _ P prog base hP σ.pc hpc
      have htg : base + off prog (min (σ.pc + 1) prog.length)
          = base + off prog σ.pc + simLen prog[σ.pc] := by
        rw [show min (σ.pc + 1) prog.length = σ.pc + 1 by omega, off_succ prog _ hpc]
        omega
      obtain ⟨a1, ni1, nf1, k1, hk1, g1, j1, h1, h2, f1, r1, r2⟩ :=
        sim_step (𝔽 := 𝔽) (P := P) prog (fun l => base + off prog (min l prog.length))
          (base + (prog.map simLen).sum) (base + off prog σ.pc) di df ni nf a σ prog[σ.pc]
          hins (hins ▸ hsh') hj es ef hc htg
      obtain ⟨a', ni', nf', k, hk, g, j, h3, h4, f, r3, r4⟩ :=
        ih (mstep 𝔽 prog σ) a1 di df ni1 nf1 j1 r1 r2 hh P base hP
      refine ⟨a', ni', nf', k1 + k, by omega, ?_, j, by omega, by omega, f1.trans f, r3, r4⟩
      rw [hmin]
      exact g1.trans g

/-- The simulator as a `RunA` judgement. -/
theorem simBlk_run (prog : Program) (T : ℕ) (σ : MState 𝔼) (a : A 𝔼) (di df : ℕ)
    (hpc : σ.pc = 0) (hj : Jr a di df 0 0) (es : a.s = σ.ir) (ef : a.fs = σ.fr)
    (hh : ((mrun 𝔽 prog T σ).instr prog).isHalt = true) :
    RunA 𝔽 (simBlk prog) a (11 * T + 1) (fun a' => ∃ ni nf, ni ≤ T ∧ nf ≤ T ∧
      Jr a' di df ni nf ∧ Frm a a' ∧ a'.s = (mrun 𝔽 prog T σ).ir ∧
      a'.fs = (mrun 𝔽 prog T σ).fr) := by
  intro P base hP
  obtain ⟨a', ni, nf, k, hk, g, j, h1, h2, f, r1, r2⟩ :=
    sim_run (𝔽 := 𝔽) prog T σ a di df 0 0 hj es ef hh P base hP
  refine ⟨a'.enc, Reach.mono ?_ hk, a', rfl, ni, nf, by omega, by omega, j, f, r1, r2⟩
  have : base + off prog (min σ.pc prog.length) = base := by
    rw [hpc]; simp [off]
  rwa [this] at g

end RoundOptVSS.Supplement.DevLC
end

section
/-! Cleanup after a subroutine, and the call wrapper. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Cleanup -/

def zjI : Blk :=
  vconst 19 (jA 0) ;; Blk.whileLt 19 16 (vload 6 19 ;; vstore 6 0 ;; vadd 19 19 18)
def zjF : Blk :=
  vconst 19 (jA 1) ;;
    Blk.whileLt 19 17 (vload 6 19 ;; fzeroB 0 ;; fstoreB 6 0 ;; vadd 19 19 18)
def zI : Blk := vconst 6 (sA 0) ;; Blk.whileLt 6 8 (vstore 6 0 ;; vadd 6 6 2)
def zF : Blk := vconst 6 (sA 0) ;; Blk.whileLt 6 10 (fzeroB 0 ;; fstoreB 6 0 ;; vadd 6 6 2)
def cleanup : Blk := zjI ;; zjF ;; zI ;; zF

/-- Only the temporaries `6, 19` among the variables change; the heap is kept. -/
structure Cl (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ 6 → i ≠ 19 → a'.v i = a.v i
  h : a'.h = a.h
  fh : a'.fh = a.fh
  j : a'.j = a.j

theorem Cl.trans {a b c : A 𝔼} (x : Cl a b) (y : Cl b c) : Cl a c :=
  ⟨fun i p q => (y.v i p q).trans (x.v i p q), y.h.trans x.h, y.fh.trans x.fh, y.j.trans x.j⟩

theorem Cl.cst {a a' : A 𝔼} (k : Cl a a') (c : Cst a) : Cst a' :=
  ⟨(k.v 0 (by omega) (by omega)).trans c.z, (k.v 1 (by omega) (by omega)).trans c.o,
    (k.v 2 (by omega) (by omega)).trans c.f⟩

theorem zjI_run {a : A 𝔼} {di df ni nf : ℕ} (hj : Jr a di df ni nf) :
    RunA 𝔽 zjI a (ni * 5 + 3) (fun a' => Cl a a' ∧ a'.fs = a.fs ∧
      ∀ k, a'.s k ≠ 0 → k < di) := by
  unfold zjI
  refine stepA (k := ni * 5 + 2) (a' := a.setv 19 (jA 0)) rfl (e_vconst a 19 _) ?_
  have k0 : Cl a (a.setv 19 (jA 0)) :=
    ⟨fun i _ h => Function.update_of_ne h _ _, rfl, rfl, rfl⟩
  refine whileA_count (c := 3) ni (fun t b => Cl a b ∧ b.v 19 = jA (2 * t) ∧ b.fs = a.fs ∧
    (∀ k, b.s k ≠ 0 → k < di ∨ ∃ t', t ≤ t' ∧ t' < ni ∧ a.j (2 * t') = sA k)) ?_ ?_ ?_ ?_ ?_ le_rfl
  · refine ⟨k0, by simp, rfl, fun k hk => ?_⟩
    rcases hj.is k hk with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, Nat.zero_le _, ht, e⟩
  · rintro t ht b ⟨k, h19, hfs, hs⟩
    have cb : Cst b := k.cst hj.c
    have h16 : b.v 16 = jA (2 * ni) := (k.v 16 (by omega) (by omega)).trans hj.v16
    refine ⟨by rw [h19, h16, jA_lt]; omega, ?_⟩
    obtain ⟨r, er⟩ := hj.ia t ht
    have ejl : b.j (2 * t) = sA r := by rw [k.j]; exact er
    refine stepA (k := 2) (a' := b.setv 6 (sA r)) rfl (ejl ▸ e_jload b 6 19 h19) ?_
    set b1 := b.setv 6 (sA r) with hb1
    have h6 : b1.v 6 = sA r := by simp [hb1]
    set b2 : A 𝔼 := { b1 with s := Function.update b1.s r 0 } with hb2
    refine stepA (k := 1) (a' := b2) rfl ?_ ?_
    · rw [e_sstore b1 6 0 h6]
      have : b1.v 0 = 0 := by simp [hb1, Function.update_apply, cb.z]
      rw [this]
    have h18 : b2.v 18 = 8 := by
      show Function.update b.v 6 (sA r) 18 = 8
      rw [Function.update_of_ne (by omega), k.v 18 (by omega) (by omega)]; exact hj.v18
    have h19' : b2.v 19 = jA (2 * t) := by
      show Function.update b.v 6 (sA r) 19 = _
      rw [Function.update_of_ne (by omega)]; exact h19
    refine lastA (a' := b2.setv 19 (jA (2 * (t + 1)))) rfl ?_ ?_
    · rw [e_vadd, h19', h18, jA_two]
    refine ⟨k.trans ⟨fun i e1 e2 => ?_, rfl, rfl, rfl⟩, by simp, hfs, fun q hq => ?_⟩
    · show Function.update (Function.update b.v 6 (sA r)) 19 _ i = b.v i
      rw [Function.update_of_ne e2, Function.update_of_ne e1]
    · change Function.update b.s r 0 q ≠ 0 at hq
      by_cases hqr : q = r
      · rw [hqr, Function.update_self] at hq; exact absurd rfl hq
      rw [Function.update_of_ne hqr] at hq
      rcases hs q hq with h | ⟨t', h1, h2, e⟩
      · exact Or.inl h
      refine Or.inr ⟨t', ?_, h2, e⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exfalso
        rw [← h, er] at e
        unfold sA at e
        omega
      · omega
  · exact fun _ _ b h => h.1.cst hj.c
  · rintro b ⟨k, h19, _, _⟩
    rw [h19, (k.v 16 (by omega) (by omega)).trans hj.v16, jA_lt]; omega
  · rintro b ⟨k, _, hfs, hs⟩
    refine ⟨k, hfs, fun q hq => ?_⟩
    rcases hs q hq with h | ⟨t', h1, h2, _⟩
    · exact h
    · omega

theorem zjF_run {a : A 𝔼} {df nf : ℕ} (hc : Cst a) (h17' : a.v 17 = jA (2 * nf + 1))
    (h18' : a.v 18 = 8) (hfa : ∀ t < nf, ∃ k, a.j (2 * t + 1) = sA k)
    (hf : ∀ k, a.fs k ≠ 0 → k < df ∨ ∃ t < nf, a.j (2 * t + 1) = sA k) :
    RunA 𝔽 zjF a (nf * 6 + 3) (fun a' => Cl a a' ∧ a'.s = a.s ∧
      ∀ k, a'.fs k ≠ 0 → k < df) := by
  unfold zjF
  refine stepA (k := nf * 6 + 2) (a' := a.setv 19 (jA 1)) rfl (e_vconst a 19 _) ?_
  have k0 : Cl a (a.setv 19 (jA 1)) :=
    ⟨fun i _ h => Function.update_of_ne h _ _, rfl, rfl, rfl⟩
  refine whileA_count (c := 4) nf (fun t b => Cl a b ∧ b.v 19 = jA (2 * t + 1) ∧ b.s = a.s ∧
    (∀ k, b.fs k ≠ 0 → k < df ∨ ∃ t', t ≤ t' ∧ t' < nf ∧ a.j (2 * t' + 1) = sA k))
    ?_ ?_ ?_ ?_ ?_ le_rfl
  · refine ⟨k0, by simp, rfl, fun k hk => ?_⟩
    rcases hf k hk with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, Nat.zero_le _, ht, e⟩
  · rintro t ht b ⟨k, h19, hss, hs⟩
    have cb : Cst b := k.cst hc
    have h17 : b.v 17 = jA (2 * nf + 1) := (k.v 17 (by omega) (by omega)).trans h17'
    refine ⟨by rw [h19, h17, jA_lt]; omega, ?_⟩
    obtain ⟨r, er⟩ := hfa t ht
    have ejl : b.j (2 * t + 1) = sA r := by rw [k.j]; exact er
    refine stepA (k := 3) (a' := b.setv 6 (sA r)) rfl (ejl ▸ e_jload b 6 19 h19) ?_
    set b1 := b.setv 6 (sA r) with hb1
    refine stepA (k := 2) (a' := b1.setfv 0 0) rfl (e_fzero b1 0) ?_
    set b1' := b1.setfv 0 0 with hb1'
    have h6 : b1'.v 6 = sA r := by simp [hb1', hb1]
    set b2 : A 𝔼 := { b1' with fs := Function.update b1'.fs r 0 } with hb2
    refine stepA (k := 1) (a' := b2) rfl ?_ ?_
    · rw [e_fsstore b1' 6 0 h6]
      have : b1'.fv 0 = 0 := by simp [hb1']
      rw [this]
    have h18 : b2.v 18 = 8 := by
      show Function.update b.v 6 (sA r) 18 = 8
      rw [Function.update_of_ne (by omega), k.v 18 (by omega) (by omega)]; exact h18'
    have h19' : b2.v 19 = jA (2 * t + 1) := by
      show Function.update b.v 6 (sA r) 19 = _
      rw [Function.update_of_ne (by omega)]; exact h19
    refine lastA (a' := b2.setv 19 (jA (2 * (t + 1) + 1))) rfl ?_ ?_
    · rw [e_vadd, h19', h18, jA_two1]
    refine ⟨k.trans ⟨fun i e1 e2 => ?_, rfl, rfl, rfl⟩, by simp, hss, fun q hq => ?_⟩
    · show Function.update (Function.update b.v 6 (sA r)) 19 _ i = b.v i
      rw [Function.update_of_ne e2, Function.update_of_ne e1]
    · change Function.update b.fs r 0 q ≠ 0 at hq
      by_cases hqr : q = r
      · rw [hqr, Function.update_self] at hq; exact absurd rfl hq
      rw [Function.update_of_ne hqr] at hq
      rcases hs q hq with h | ⟨t', h1, h2, e⟩
      · exact Or.inl h
      refine Or.inr ⟨t', ?_, h2, e⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exfalso
        rw [← h, er] at e
        unfold sA at e
        omega
      · omega
  · exact fun _ _ b h => h.1.cst hc
  · rintro b ⟨k, h19, _, _⟩
    rw [h19, (k.v 17 (by omega) (by omega)).trans h17', jA_lt]; omega
  · rintro b ⟨k, _, hss, hs⟩
    refine ⟨k, hss, fun q hq => ?_⟩
    rcases hs q hq with h | ⟨t', h1, h2, _⟩
    · exact h
    · omega

theorem zI_run {a : A 𝔼} {di : ℕ} (hc : Cst a) (h8 : a.v 8 = sA di)
    (hs : ∀ k, a.s k ≠ 0 → k < di) :
    RunA 𝔽 zI a (di * 4 + 3) (fun a' => Cl a a' ∧ a'.fs = a.fs ∧ a'.s = fun _ => 0) := by
  unfold zI
  refine stepA (k := di * 4 + 2) (a' := a.setv 6 (sA 0)) rfl (e_vconst a 6 _) ?_
  have k0 : Cl a (a.setv 6 (sA 0)) := ⟨fun i h _ => Function.update_of_ne h _ _, rfl, rfl, rfl⟩
  refine whileA_count (c := 2) di (fun t b => Cl a b ∧ b.v 6 = sA t ∧ b.fs = a.fs ∧
    (∀ k, b.s k ≠ 0 → t ≤ k ∧ k < di)) ?_ ?_ ?_ ?_ ?_ le_rfl
  · exact ⟨k0, by simp, rfl, fun k hk => ⟨Nat.zero_le _, hs k hk⟩⟩
  · rintro t ht b ⟨k, h6, hfs, hb⟩
    have cb : Cst b := k.cst hc
    refine ⟨by rw [h6, (k.v 8 (by omega) (by omega)).trans h8, sA_lt]; exact ht, ?_⟩
    set b1 : A 𝔼 := { b with s := Function.update b.s t 0 } with hb1
    refine stepA (k := 1) (a' := b1) rfl ?_ ?_
    · rw [e_sstore b 6 0 h6, cb.z]
    refine lastA (a' := b1.setv 6 (sA (t + 1))) rfl ?_ ?_
    · rw [e_vadd]
      show (b1.setv 6 (b.v 6 + b.v 2)).enc = _
      rw [h6, cb.f, sA_succ]
    refine ⟨k.trans ⟨fun i e1 _ => Function.update_of_ne e1 _ _, rfl, rfl, rfl⟩, by simp, hfs,
      fun q hq => ?_⟩
    change Function.update b.s t 0 q ≠ 0 at hq
    by_cases hqt : q = t
    · rw [hqt, Function.update_self] at hq; exact absurd rfl hq
    rw [Function.update_of_ne hqt] at hq
    obtain ⟨h1, h2⟩ := hb q hq
    exact ⟨by omega, h2⟩
  · exact fun _ _ b h => h.1.cst hc
  · rintro b ⟨k, h6, _, _⟩
    rw [h6, (k.v 8 (by omega) (by omega)).trans h8, sA_lt]; omega
  · rintro b ⟨k, _, hfs, hb⟩
    refine ⟨k, hfs, funext fun q => ?_⟩
    by_contra h
    have := hb q h
    omega

theorem zF_run {a : A 𝔼} {df : ℕ} (hc : Cst a) (h10 : a.v 10 = sA df)
    (hs : ∀ k, a.fs k ≠ 0 → k < df) :
    RunA 𝔽 zF a (df * 5 + 3) (fun a' => Cl a a' ∧ a'.s = a.s ∧ a'.fs = fun _ => 0) := by
  unfold zF
  refine stepA (k := df * 5 + 2) (a' := a.setv 6 (sA 0)) rfl (e_vconst a 6 _) ?_
  have k0 : Cl a (a.setv 6 (sA 0)) := ⟨fun i h _ => Function.update_of_ne h _ _, rfl, rfl, rfl⟩
  refine whileA_count (c := 3) df (fun t b => Cl a b ∧ b.v 6 = sA t ∧ b.s = a.s ∧
    (∀ k, b.fs k ≠ 0 → t ≤ k ∧ k < df)) ?_ ?_ ?_ ?_ ?_ le_rfl
  · exact ⟨k0, by simp, rfl, fun k hk => ⟨Nat.zero_le _, hs k hk⟩⟩
  · rintro t ht b ⟨k, h6, hss, hb⟩
    have cb : Cst b := k.cst hc
    refine ⟨by rw [h6, (k.v 10 (by omega) (by omega)).trans h10, sA_lt]; exact ht, ?_⟩
    refine stepA (k := 2) (a' := b.setfv 0 0) rfl (e_fzero b 0) ?_
    set b0 := b.setfv 0 0 with hb0
    set b1 : A 𝔼 := { b0 with fs := Function.update b0.fs t 0 } with hb1
    refine stepA (k := 1) (a' := b1) rfl ?_ ?_
    · rw [e_fsstore b0 6 0 (k := t) h6]
      have : b0.fv 0 = 0 := by simp [hb0]
      rw [this]
    refine lastA (a' := b1.setv 6 (sA (t + 1))) rfl ?_ ?_
    · rw [e_vadd]
      show (b1.setv 6 (b.v 6 + b.v 2)).enc = _
      rw [h6, cb.f, sA_succ]
    refine ⟨k.trans ⟨fun i e1 _ => Function.update_of_ne e1 _ _, rfl, rfl, rfl⟩, by simp, hss,
      fun q hq => ?_⟩
    change Function.update b.fs t 0 q ≠ 0 at hq
    by_cases hqt : q = t
    · rw [hqt, Function.update_self] at hq; exact absurd rfl hq
    rw [Function.update_of_ne hqt] at hq
    obtain ⟨h1, h2⟩ := hb q hq
    exact ⟨by omega, h2⟩
  · exact fun _ _ b h => h.1.cst hc
  · rintro b ⟨k, h6, _, _⟩
    rw [h6, (k.v 10 (by omega) (by omega)).trans h10, sA_lt]; omega
  · rintro b ⟨k, _, hss, hb⟩
    refine ⟨k, hss, funext fun q => ?_⟩
    by_contra h
    have := hb q h
    omega

theorem cleanup_run {a : A 𝔼} {di df ni nf : ℕ} (hj : Jr a di df ni nf) :
    RunA 𝔽 cleanup a (ni * 5 + nf * 6 + di * 4 + df * 5 + 12) (fun a' => Cst a' ∧ Cl a a' ∧
      (a'.s = fun _ => 0) ∧ a'.fs = fun _ => 0) := by
  unfold cleanup
  refine seqA' (k1 := ni * 5 + 3) (k2 := nf * 6 + di * 4 + df * 5 + 9) (zjI_run hj) ?_ (by omega)
  rintro a1 ⟨k1, fs1, s1⟩
  have c1 := k1.cst hj.c
  refine seqA' (k1 := nf * 6 + 3) (k2 := di * 4 + df * 5 + 6)
    (zjF_run (df := df) (nf := nf) c1 ((k1.v 17 (by omega) (by omega)).trans hj.v17)
      ((k1.v 18 (by omega) (by omega)).trans hj.v18)
      (fun t ht => by rw [k1.j]; exact hj.fa t ht)
      (fun k hk => by rw [k1.j]; rw [fs1] at hk; exact hj.fs k hk)) ?_ (by omega)
  rintro a2 ⟨k2, s2, f2⟩
  have c2 := k2.cst c1
  have k12 := k1.trans k2
  refine seqA' (k1 := di * 4 + 3) (k2 := df * 5 + 3)
    (zI_run (di := di) c2 ((k12.v 8 (by omega) (by omega)).trans hj.v8)
      (fun k hk => s1 k (by rwa [s2] at hk))) ?_ (by omega)
  rintro a3 ⟨k3, fs3, s3⟩
  have c3 := k3.cst c2
  have k13 := k12.trans k3
  refine (zF_run (df := df) c3 ((k13.v 10 (by omega) (by omega)).trans hj.v10)
    (fun k hk => f2 k (by rwa [fs3] at hk))).mono le_rfl ?_
  rintro a4 ⟨k4, s4, f4⟩
  exact ⟨k4.cst c3, k13.trans k4, s4.trans s3, f4⟩

/-! ## The call wrapper -/

def callPre (emit : Blk) (prog : Program) : Blk :=
  vconst 8 (sA 0) ;; vconst 10 (sA 0) ;; emit ;; vconst 16 (jA 0) ;; vconst 17 (jA 1) ;;
    vconst 18 8 ;; simBlk prog

theorem wr_zero_getD {α : Type} (d : α) (l : List α) :
    wr (fun _ => d) 0 l = fun i => l.getD i d := by
  funext i
  unfold wr
  split
  · next h =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  · next h =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem map_range_eq {α : Type} {n : ℕ} {f : ℕ → α} {l : List α}
    (h : l = (List.range n).map f) : n = l.length ∧ ∀ k (hk : k < l.length), f k = l[k] := by
  subst h
  exact ⟨by simp, fun k hk => by simp⟩

/-- The simulated registers hold the output `w`. -/
structure Outp (a : A 𝔼) (w : MVal 𝔼) : Prop where
  n0 : (a.s 0).toNat = w.ints.length
  n1 : (a.s 1).toNat = w.flds.length
  ints : Seg a.s 2 w.ints
  flds : Seg a.fs 0 w.flds

theorem callPre_run {a : A 𝔼} (hc : Cst a) (hs : a.s = fun _ => 0) (hf : a.fs = fun _ => 0)
    {emit : Blk} {prog : Program} {v w : MVal 𝔼} {ke B L : ℕ} (hL : 20 ≤ L)
    (hem : ∀ a1, Cst a1 → Keep 20 a a1 → Em 𝔽 L emit a1 v.ints v.flds ke)
    (hrun : RunsWithin 𝔽 prog v w B) :
    RunA 𝔽 (callPre emit prog) a (ke + 11 * B + 6) (fun a' =>
      (∃ ni nf, ni ≤ B ∧ nf ≤ B ∧ Jr a' v.ints.length v.flds.length ni nf) ∧ Outp a' w ∧
      a'.h = a.h ∧ a'.fh = a.fh ∧ (∀ i, i < 3 ∨ L ≤ i → a'.v i = a.v i)) := by
  obtain ⟨t, htB, hhalt, hoi, hof⟩ := hrun
  unfold callPre
  refine stepA (k := ke + 11 * B + 5) (a' := a.setv 8 (sA 0)) rfl (e_vconst a 8 _) ?_
  refine stepA (k := ke + 11 * B + 4) (a' := (a.setv 8 (sA 0)).setv 10 (sA 0)) rfl
    (e_vconst _ 10 _) ?_
  set a1 := (a.setv 8 (sA 0)).setv 10 (sA 0) with ha1
  have c1 : Cst a1 := (hc.setv (by omega) _).setv (by omega) _
  have k1 : Keep 20 a a1 :=
    ((Keep.rfl' 20 a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  refine seqA' (k1 := ke) (k2 := 11 * B + 4)
    (hem a1 c1 k1 0 0 (by simp [ha1, Function.update_apply]) (by simp [ha1])) ?_ (by omega)
  rintro a2 ⟨c2, w2⟩
  refine stepA (k := 11 * B + 3) (a' := a2.setv 16 (jA 0)) rfl (e_vconst a2 16 _) ?_
  refine stepA (k := 11 * B + 2) (a' := (a2.setv 16 (jA 0)).setv 17 (jA 1)) rfl
    (e_vconst _ 17 _) ?_
  refine stepA (k := 11 * B + 1) (a' := ((a2.setv 16 (jA 0)).setv 17 (jA 1)).setv 18 8) rfl
    (e_vconst _ 18 _) ?_
  set a3 := ((a2.setv 16 (jA 0)).setv 17 (jA 1)).setv 18 8 with ha3
  have c3 : Cst a3 := ((c2.setv (by omega) _).setv (by omega) _).setv (by omega) _
  have a3v : ∀ i, i ≠ 16 → i ≠ 17 → i ≠ 18 → a3.v i = a2.v i := by
    intro i e1 e2 e3
    simp [ha3, Function.update_apply, e1, e2, e3]
  have es : a3.s = fun i => v.ints.getD i 0 := by
    show a2.s = _
    rw [w2.s, k1.s, hs, wr_zero_getD]
  have ef : a3.fs = fun i => v.flds.getD i 0 := by
    show a2.fs = _
    rw [w2.fs, k1.fs, hf, wr_zero_getD]
  have j3 : Jr a3 v.ints.length v.flds.length 0 0 := by
    refine ⟨c3, ?_, ?_, ?_, ?_, ?_, ?_, fun t h => by omega, ?_, fun t h => by omega⟩
    · rw [a3v 8 (by omega) (by omega) (by omega), w2.pi, Nat.zero_add]
    · rw [a3v 10 (by omega) (by omega) (by omega), w2.pf, Nat.zero_add]
    · simp [ha3, Function.update_apply]
    · simp [ha3, Function.update_apply]
    · simp [ha3]
    · intro k hk
      left
      by_contra h
      rw [es] at hk
      apply hk
      show v.ints.getD k 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · intro k hk
      left
      by_contra h
      rw [ef] at hk
      apply hk
      show v.flds.getD k 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hsim := simBlk_run (𝔽 := 𝔽) prog t (minit v) a3 v.ints.length v.flds.length rfl j3
    es ef hhalt
  refine hsim.mono (by omega) ?_
  rintro a4 ⟨ni, nf, hni, hnf, j4, f4, s4, fs4⟩
  refine ⟨⟨ni, nf, by omega, by omega, j4⟩, ?_, ?_, ?_, ?_⟩
  · unfold moutInts at hoi
    unfold moutFlds at hof
    obtain ⟨n0, e0⟩ := map_range_eq hoi
    obtain ⟨n1, e1⟩ := map_range_eq hof
    refine ⟨by rw [s4]; exact n0, by rw [s4]; exact n1, ?_, ?_⟩
    · intro k hk
      rw [s4, Nat.add_comm]
      exact e0 k hk
    · intro k hk
      rw [fs4, Nat.zero_add]
      exact e1 k hk
  · rw [f4.h]; show a2.h = a.h; rw [w2.h, k1.h]
  · rw [f4.fh]; show a2.fh = a.fh; rw [w2.fh, k1.fh]
  · intro i hi
    rw [f4.v i (by omega) (by omega) (by omega), a3v i (by omega) (by omega) (by omega),
      w2.v i hi, k1.v i (by omega)]

end RoundOptVSS.Supplement.DevLC
end

section
/-!
The input of the local computation as raw data, the global pointers into it, and the serialisers
of the inputs of `Out` and `Search`.
Global variables: `100,101` own parameters; `102,103` mask parameter list; `104` `λ`; `105` `ℓ`;
`106` `i`; `107` `n`; `108` `m`; `109` `n+1`; `110,111` instance states; `112,113` deposits;
`114,115` reconstruction broadcasts; `120,121` the key table (flags, field pointers); `122` the
indicator table of `Z`.
-/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## The data -/

structure Rc (𝔼 : Type) where
  msgs : List (MVal 𝔼)
  dep : List 𝔼
  opens : List (MVal 𝔼)
  mask : List 𝔼

def flV (l : List 𝔼) : MVal 𝔼 := MVal.ofList (l.map MVal.fld)

def optV : Option (MVal 𝔼) → MVal 𝔼
  | none => .int 0
  | some x => .cons (.int 1) x

def Rc.val (c : Rc 𝔼) : MVal 𝔼 :=
  MVal.ofList [MVal.ofList c.msgs, flV c.dep, MVal.ofList c.opens, flV c.mask]

structure Data (𝔼 : Type) where
  n : ℕ
  ℓ : ℕ
  i : ℕ
  parP : MVal 𝔼
  mpar : List (MVal 𝔼)
  lam : 𝔼
  inV : MVal 𝔼
  Rv : MVal 𝔼
  inst : List (MVal 𝔼)
  dep : List (Option (List 𝔼))
  recs : List (Option (Rc 𝔼))

def Data.m (D : Data 𝔼) : ℕ := (D.n + 1) * D.ℓ

def Data.depL (D : Data 𝔼) : List (MVal 𝔼) := D.dep.map fun o => optV (o.map flV)
def Data.recL (D : Data 𝔼) : List (MVal 𝔼) := D.recs.map fun o => optV (o.map Rc.val)
def Data.parV (D : Data 𝔼) : MVal 𝔼 :=
  MVal.ofList [D.parP, MVal.ofList D.mpar, .fld D.lam, .int D.ℓ]
def Data.stV (D : Data 𝔼) : MVal 𝔼 :=
  MVal.ofList [D.inV, D.Rv, MVal.ofList D.inst, MVal.ofList D.depL, MVal.ofList D.recL]
def Data.inpV (D : Data 𝔼) : MVal 𝔼 := MVal.ofList [D.parV, .int D.i, D.stV]

def Data.tau (D : Data 𝔼) (a j : ℕ) : Option (MVal 𝔼) :=
  (D.recs[j]?.join).bind fun c => c.opens[a]?

def Data.parOf (D : Data 𝔼) (a : ℕ) : MVal 𝔼 :=
  if a = 0 then D.parP else D.mpar.getD (a - 1) .nil

def Data.instOf (D : Data 𝔼) (a : ℕ) : MVal 𝔼 := D.inst.getD a .nil

abbrev KeyT (𝔼 : Type) (n ℓ : ℕ) := Fin n → Option (Fin ℓ → 𝔼)

def Data.keyV (D : Data 𝔼) (K : KeyT 𝔼 D.n D.ℓ) : MVal 𝔼 :=
  MVal.ofList (List.ofFn fun j => optV ((K j).map fun v => flV (List.ofFn v)))

def Data.tauV (D : Data 𝔼) (a : ℕ) : MVal 𝔼 :=
  MVal.ofList (List.ofFn fun j : Fin D.n => optV (D.tau a j))

def Data.zV (D : Data 𝔼) (Z : Finset (Fin D.n)) : MVal 𝔼 :=
  MVal.ofList (List.ofFn fun j : Fin D.n => .int (if j ∈ Z then 1 else 0))

def Data.outInV (D : Data 𝔼) (a : ℕ) (K : KeyT 𝔼 D.n D.ℓ) : MVal 𝔼 :=
  MVal.ofList [D.parOf a, .int D.i, D.instOf a, D.keyV K, D.tauV a]

def Data.searchInV (D : Data 𝔼) (a : ℕ) (Z : Finset (Fin D.n)) (K : KeyT 𝔼 D.n D.ℓ) (b : ℤ) :
    MVal 𝔼 :=
  MVal.ofList [D.parOf a, .int D.i, D.instOf a, D.tauV a, D.zV Z, D.keyV K, .int b]

/-! ## The globals -/

structure GPb (HI FHI : ℕ) (a : A 𝔼) (g : ℕ) (u : MVal 𝔼) : Prop where
  ex : ∃ x y : ℕ, a.v g = hA x ∧ a.v (g + 1) = hA y ∧ ValAt a x y u ∧
    x + u.ints.length ≤ HI ∧ y + u.flds.length ≤ FHI

/-- Agreement on the input region of the heap and on the global variables. -/
structure Agr (HI FHI : ℕ) (a a' : A 𝔼) : Prop where
  h : ∀ x < HI, a'.h x = a.h x
  fh : ∀ y < FHI, a'.fh y = a.fh y
  v : ∀ g, 100 ≤ g → g < 116 → a'.v g = a.v g

theorem GPb.agr {HI FHI : ℕ} {a a' : A 𝔼} {g : ℕ} {u : MVal 𝔼} (G : GPb HI FHI a g u)
    (k : Agr HI FHI a a') (hg : 100 ≤ g) (hg' : g + 1 < 116) : GPb HI FHI a' g u := by
  obtain ⟨x, y, p, q, ⟨v1, v2⟩, b1, b2⟩ := G.ex
  refine ⟨x, y, (k.v g hg (by omega)).trans p, (k.v (g + 1) (by omega) hg').trans q,
    ⟨fun t ht => ?_, fun t ht => ?_⟩, b1, b2⟩
  · rw [k.h _ (by omega)]; exact v1 t ht
  · rw [k.fh _ (by omega)]; exact v2 t ht

theorem GPb.gp {HI FHI : ℕ} {a : A 𝔼} {g : ℕ} {u : MVal 𝔼} (G : GPb HI FHI a g u) :
    GP a g u := by
  obtain ⟨x, y, p, q, v, _⟩ := G.ex
  exact ⟨x, y, p, q, v⟩

structure Gl (HI FHI : ℕ) (D : Data 𝔼) (a : A 𝔼) : Prop where
  par : GPb HI FHI a 100 D.parP
  mks : GPb HI FHI a 102 (MVal.ofList D.mpar)
  lam : ∃ y < FHI, a.v 104 = hA y ∧ a.fh y = D.lam
  ell : a.v 105 = (D.ℓ : ℤ)
  i : a.v 106 = (D.i : ℤ)
  n : a.v 107 = (D.n : ℤ)
  m : a.v 108 = (D.m : ℤ)
  np1 : a.v 109 = ((D.n + 1 : ℕ) : ℤ)
  inst : GPb HI FHI a 110 (MVal.ofList D.inst)
  dep : GPb HI FHI a 112 (MVal.ofList D.depL)
  rec_ : GPb HI FHI a 114 (MVal.ofList D.recL)

theorem Gl.agr {HI FHI : ℕ} {D : Data 𝔼} {a a' : A 𝔼} (G : Gl HI FHI D a)
    (k : Agr HI FHI a a') : Gl HI FHI D a' := by
  refine ⟨G.par.agr k (by omega) (by omega), G.mks.agr k (by omega) (by omega), ?_,
    (k.v 105 (by omega) (by omega)).trans G.ell, (k.v 106 (by omega) (by omega)).trans G.i,
    (k.v 107 (by omega) (by omega)).trans G.n, (k.v 108 (by omega) (by omega)).trans G.m,
    (k.v 109 (by omega) (by omega)).trans G.np1, G.inst.agr k (by omega) (by omega),
    G.dep.agr k (by omega) (by omega), G.rec_.agr k (by omega) (by omega)⟩
  obtain ⟨y, hy, p, e⟩ := G.lam
  exact ⟨y, hy, (k.v 104 (by omega) (by omega)).trans p, (k.fh y hy).trans e⟩

/-- Sizes: `W` bounds the input and `n`, `ℓ`; the lists have the lengths that the emitters use. -/
structure Sz (D : Data 𝔼) (W : ℕ) : Prop where
  inp : lz D.inpV ≤ W
  n : D.n ≤ W
  ell : D.ℓ ≤ W
  mpar : D.mpar.length = D.n
  inst : D.inst.length = D.n + 1
  w : 20 ≤ W

section Sizes
variable {D : Data 𝔼} {W : ℕ} (S : Sz D W)
include S

theorem Sz.parV : lz D.parV ≤ W :=
  (lz_mem [D.parV, .int D.i, D.stV] D.parV (by simp)).trans S.inp
theorem Sz.stV : lz D.stV ≤ W :=
  (lz_mem [D.parV, .int D.i, D.stV] D.stV (by simp)).trans S.inp
theorem Sz.parP : lz D.parP ≤ W :=
  (lz_mem [D.parP, MVal.ofList D.mpar, .fld D.lam, .int D.ℓ] D.parP (by simp)).trans S.parV
theorem Sz.mks : lz (MVal.ofList D.mpar) ≤ W :=
  (lz_mem [D.parP, MVal.ofList D.mpar, .fld D.lam, .int D.ℓ] _ (by simp)).trans S.parV
theorem Sz.stm (u : MVal 𝔼)
    (h : u ∈ [D.inV, D.Rv, MVal.ofList D.inst, MVal.ofList D.depL, MVal.ofList D.recL]) :
    lz u ≤ W := (lz_mem _ u h).trans S.stV
theorem Sz.instL : lz (MVal.ofList D.inst) ≤ W := S.stm _ (by simp)
theorem Sz.recL : lz (MVal.ofList D.recL) ≤ W := S.stm _ (by simp)

theorem Sz.parOf (a : ℕ) : lz (D.parOf a) ≤ W := by
  unfold Data.parOf
  split
  · exact S.parP
  · rw [List.getD_eq_getElem?_getD]
    cases h : D.mpar[a - 1]? with
    | none => simp [lz, MVal.ints]; have := S.w; omega
    | some u => exact (lz_mem _ _ (List.mem_of_getElem? h)).trans S.mks

theorem Sz.instOf (a : ℕ) : lz (D.instOf a) ≤ W := by
  unfold Data.instOf
  rw [List.getD_eq_getElem?_getD]
  cases h : D.inst[a]? with
  | none => simp [lz, MVal.ints]; have := S.w; omega
  | some u => exact (lz_mem _ _ (List.mem_of_getElem? h)).trans S.instL

theorem Sz.rc {j : ℕ} {c : Rc 𝔼} (h : D.recs[j]? = some (some c)) : lz c.val ≤ W := by
  have hm : optV (some c.val) ∈ D.recL := by
    refine List.mem_map.2 ⟨some c, List.mem_of_getElem? h, rfl⟩
  have := (lz_mem _ _ hm).trans S.recL
  simp only [optV, lz_cons] at this
  omega

theorem Sz.opens {j : ℕ} {c : Rc 𝔼} (h : D.recs[j]? = some (some c)) :
    lz (MVal.ofList c.opens) ≤ W :=
  (lz_mem [MVal.ofList c.msgs, flV c.dep, MVal.ofList c.opens, flV c.mask] _ (by simp)).trans
    (S.rc h)

theorem Sz.tau {a j : ℕ} {u : MVal 𝔼} (h : D.tau a j = some u) : lz u ≤ W := by
  unfold Data.tau at h
  cases hr : D.recs[j]? with
  | none => rw [hr] at h; simp at h
  | some o =>
    cases o with
    | none => rw [hr] at h; simp at h
    | some c =>
      rw [hr] at h
      simp at h
      exact (lz_mem _ _ (List.mem_of_getElem? h)).trans (S.opens hr)

end Sizes

/-! ## Navigation -/

/-- Only the variables used for navigation change. -/
structure Nav (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ 8 ≤ i → i ≠ 14 → i ≠ 15 → i ≠ 21 → i ≠ 22 → i ≠ 23 → a'.v i = a.v i
  s : a'.s = a.s
  h : a'.h = a.h
  j : a'.j = a.j
  fs : a'.fs = a.fs
  fh : a'.fh = a.fh
  fx : a'.fx = a.fx

theorem Nav.rfl' (a : A 𝔼) : Nav a a := ⟨fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Nav.trans {a b c : A 𝔼} (x : Nav a b) (y : Nav b c) : Nav a c :=
  ⟨fun i p q r s t u => (y.v i p q r s t u).trans (x.v i p q r s t u), y.s.trans x.s,
    y.h.trans x.h, y.j.trans x.j, y.fs.trans x.fs, y.fh.trans x.fh, y.fx.trans x.fx⟩
theorem Keep.nav {a a' : A 𝔼} (k : Keep 8 a a') : Nav a a' :=
  ⟨fun i p _ _ _ _ _ => k.v i p, k.s, k.h, k.j, k.fs, k.fh, k.fx⟩
theorem Nav.setv {a b : A 𝔼} (x : Nav a b) {d : ℕ}
    (hd : d = 14 ∨ d = 15 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ (3 ≤ d ∧ d < 8)) (z : ℤ) :
    Nav a (b.setv d z) := by
  refine ⟨fun i p q r s t u => ?_, x.s, x.h, x.j, x.fs, x.fh, x.fx⟩
  show Function.update b.v d z i = a.v i
  rw [Function.update_of_ne (by omega)]
  exact x.v i p q r s t u
theorem Nav.keep {a a' : A 𝔼} (x : Nav a a') {L : ℕ} (hL : 24 ≤ L) : Keep L a a' :=
  ⟨fun i p => x.v i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    x.s, x.h, x.j, x.fs, x.fh, x.fx⟩
theorem Nav.cst {a a' : A 𝔼} (x : Nav a a') (c : Cst a) : Cst a' :=
  ⟨(x.v 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c.z,
    (x.v 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c.o,
    (x.v 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c.f⟩

theorem Pt.congr {a a' : A 𝔼} {u : MVal 𝔼} (h : Pt a u) (h3 : a'.v 3 = a.v 3)
    (h4 : a'.v 4 = a.v 4) (hh : a'.h = a.h) (hf : a'.fh = a.fh) : Pt a' u :=
  h.keep_vars h3 h4 hh hf

theorem seek_nav {a : A 𝔼} (hc : Cst a) {vs : List (MVal 𝔼)} (h : Pt a (MVal.ofList vs))
    {kv K W : ℕ} (hkv : 22 ≤ kv) (hK : a.v kv = (K : ℤ)) (hKW : K ≤ W)
    (hL : lz (MVal.ofList vs) ≤ W) :
    RunA 𝔽 (seek kv) a (W * (16 * W + 11) + 4) (fun a' => Cst a' ∧ Nav a a' ∧
      Pt a' (MVal.ofList (vs.drop K))) := by
  refine (seek_run hc h hkv hK).mono ?_ ?_
  · have : 16 * lz (MVal.ofList vs) + 11 ≤ 16 * W + 11 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hKW this) 4
  rintro a' ⟨c, k, p, f⟩
  refine ⟨c, ⟨fun i h q r s _ _ => ?_, k.s, k.h, k.j, k.fs, k.fh, k.fx⟩, p⟩
  rcases h with h | h
  · exact k.v i (Or.inl h)
  · exact f i h q r s

theorem load_nav {a : A 𝔼} (hc : Cst a) {g : ℕ} (hg : 8 ≤ g) {u : MVal 𝔼} (h : GP a g u) :
    RunA 𝔽 (load g) a 2 (fun a' => Cst a' ∧ Nav a a' ∧ Pt a' u) :=
  (load_run hc hg h).mono le_rfl fun _ ⟨c, k, p⟩ => ⟨c, k.nav, p⟩

theorem car_nav {a : A 𝔼} (hc : Cst a) {u w : MVal 𝔼} (h : Pt a (.cons u w)) :
    RunA 𝔽 car a 1 (fun a' => Cst a' ∧ Nav a a' ∧ Pt a' u) :=
  (car_run hc h).mono le_rfl fun _ ⟨c, k, p⟩ => ⟨c, k.nav, p⟩

/-- `15 := tag at the cursor`, `14 := 2`. -/
def peek2 : Blk := vconst 14 2 ;; peek

theorem peek2_nav {a : A 𝔼} (hc : Cst a) {u : MVal 𝔼} (h : Pt a u) :
    RunA 𝔽 peek2 a 2 (fun a' => Cst a' ∧ Nav a a' ∧ Pt a' u ∧ a'.v 14 = 2 ∧
      a'.v 15 = tagOf u ∧ a'.v 23 = a.v 23) := by
  unfold peek2
  refine stepA (k := 1) (a' := a.setv 14 2) rfl (e_vconst a 14 2) ?_
  have c1 : Cst (a.setv 14 2) := hc.setv (by omega) _
  have n1 : Nav a (a.setv 14 2) := (Nav.rfl' a).setv (by omega) _
  have p1 : Pt (a.setv 14 2) u :=
    h.congr (by simp [Function.update_apply]) (by simp [Function.update_apply]) rfl rfl
  refine (peek_run c1 p1).mono le_rfl ?_
  rintro a2 ⟨c2, k2, p2, t2, e14, f⟩
  have e23 : a2.v 23 = a.v 23 := by
    rw [f 23 (by omega)]; simp [Function.update_apply]
  refine ⟨c2, ⟨fun i p q r s t w => ?_, k2.s, k2.h, k2.j, k2.fs, k2.fh, k2.fx⟩, p2, ?_, t2, e23⟩
  · rw [f i r]; exact n1.v i p q r s t w
  · rw [e14]; simp

/-- The element number `v kv` of the list saved at `g`. -/
def navEl (g kv : ℕ) : Blk := load g ;; seek kv ;; car

theorem navEl_nav {a : A 𝔼} (hc : Cst a) {g kv K W : ℕ} (hg : 8 ≤ g) (hkv : 24 ≤ kv)
    {vs : List (MVal 𝔼)} (h : GP a g (MVal.ofList vs)) (hK : a.v kv = (K : ℤ))
    (hlt : K < vs.length) (hL : lz (MVal.ofList vs) ≤ W) :
    RunA 𝔽 (navEl g kv) a (W * (16 * W + 11) + 7) (fun a' => Cst a' ∧ Nav a a' ∧
      Pt a' (vs[K])) := by
  unfold navEl
  refine seqA' (k1 := 2) (k2 := W * (16 * W + 11) + 5) (load_nav hc hg h) ?_ (by omega)
  rintro a1 ⟨c1, n1, p1⟩
  have hK1 : a1.v kv = (K : ℤ) := (n1.v kv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans hK
  have hKW : K ≤ W := by
    have := length_le_lz vs
    omega
  refine seqA' (k1 := W * (16 * W + 11) + 4) (k2 := 1)
    (seek_nav c1 p1 (by omega) hK1 hKW hL) ?_ (by omega)
  rintro a2 ⟨c2, n2, p2⟩
  rw [List.drop_eq_getElem_cons hlt] at p2
  refine (car_nav c2 (u := vs[K]) (w := MVal.ofList (vs.drop (K + 1))) p2).mono le_rfl ?_
  rintro a3 ⟨c3, n3, p3⟩
  exact ⟨c3, n1.trans (n2.trans n3), p3⟩

/-! ## Emitter combinators -/

theorem Em.ite {L x y k : ℕ} {b1 b2 : Blk} {a : A 𝔼} {li : List ℤ} {lf : List 𝔼}
    (ht : a.v x < a.v y → Em 𝔽 L b1 a li lf k)
    (hf : ¬ a.v x < a.v y → Em 𝔽 L b2 a li lf k) :
    Em 𝔽 L (Blk.ifLt x y b1 b2) a li lf (k + 2) := by
  intro di df hd hf'
  refine ifA (fun h => ht h di df hd hf') fun h => ?_
  exact (hf h di df hd hf').mono le_rfl fun _ ⟨c, w⟩ => ⟨c, c, w⟩

variable (𝔽) in
/-- The block emits the value `u`. -/
abbrev EmV (L : ℕ) (b : Blk) (a : A 𝔼) (u : MVal 𝔼) (k : ℕ) : Prop :=
  Em 𝔽 L b a u.ints u.flds k

def emCons (b1 b2 : Blk) : Blk := emTag 3 ;; b1 ;; b2

theorem emv_cons {L k1 k2 k : ℕ} {b1 b2 : Blk} {a : A 𝔼} {u w : MVal 𝔼} (hc : Cst a)
    (hL : 20 ≤ L)
    (h1 : ∀ a1, Cst a1 → Same L a a1 → EmV 𝔽 L b1 a1 u k1)
    (h2 : ∀ a1, Cst a1 → Same L a a1 → EmV 𝔽 L b2 a1 w k2) (hk : 3 + k1 + k2 ≤ k) :
    EmV 𝔽 L (emCons b1 b2) a (.cons u w) k := by
  have key : Em 𝔽 L (emTag 3 ;; b1 ;; b2) a ([3] ++ (u.ints ++ w.ints))
      ([] ++ (u.flds ++ w.flds)) (3 + (k1 + k2)) := by
    refine Em.seq ((emTag_em hc 3).mono hL le_rfl) fun a1 c1 s1 => ?_
    refine Em.seq (h1 a1 c1 s1) fun a2 c2 s2 => ?_
    refine h2 a2 c2 ⟨fun i p q r => (s2.v i p q r).trans (s1.v i p q r), s2.h.trans s1.h,
      s2.j.trans s1.j, s2.fh.trans s1.fh, s2.fx.trans s1.fx⟩
  exact key.cast (by simp [MVal.ints]) (by simp [MVal.flds]) (by omega)

theorem emv_nil {a : A 𝔼} (hc : Cst a) : EmV 𝔽 20 (emTag 2) a .nil 3 := emTag_em hc 2

def emInt (x : ℕ) : Blk := emTag 0 ;; emVar x

theorem emv_int {L x : ℕ} {a : A 𝔼} (hc : Cst a) (hL : 20 ≤ L) (hx : L ≤ x) {z : ℤ}
    (hz : a.v x = z) : EmV 𝔽 L (emInt x) a (.int z) 5 := by
  have key : Em 𝔽 L (emInt x) a ([0] ++ [z]) ([] ++ []) (3 + 2) := by
    refine Em.seq ((emTag_em hc 0).mono hL le_rfl) fun a1 c1 s1 => ?_
    have e : a1.v x = z := (s1.v x (by omega) (by omega) (by omega)).trans hz
    exact ((emVar_em c1 x).mono hL le_rfl).cast (by rw [e]) rfl le_rfl
  exact key.cast rfl rfl le_rfl

def emLit (c : ℤ) : Blk := emTag 0 ;; emTag c

theorem emv_lit {a : A 𝔼} (hc : Cst a) (c : ℤ) : EmV 𝔽 20 (emLit c) a (.int c) 6 := by
  have key : Em 𝔽 20 (emLit c) a ([0] ++ [c]) ([] ++ []) (3 + 3) :=
    Em.seq (emTag_em hc 0) fun a1 c1 _ => emTag_em c1 c
  exact key.cast rfl rfl le_rfl

def emOptNone : Blk := emLit 0

def emOptSome (b : Blk) : Blk := emCons (emLit 1) b

/-- A copy of the value at the cursor. -/
theorem emv_copy {L W : ℕ} {a : A 𝔼} (hc : Cst a) (hL : 20 ≤ L) {u : MVal 𝔼} (h : Pt a u)
    (hW : lz u ≤ W) : EmV 𝔽 L copyVal a u (28 * W + 15) :=
  (copyVal_em hc h).mono hL (by omega)

def emFor (c nv : ℕ) (b : Blk) : Blk :=
  vconst c 0 ;; Blk.whileLt c nv (emTag 3 ;; b ;; vadd c c 1) ;; emTag 2

/-- Agreement for the body of a serialising loop with counter `c`. -/
structure SameX (c : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ c < i → a'.v i = a.v i
  h : a'.h = a.h
  j : a'.j = a.j
  fh : a'.fh = a.fh
  fx : a'.fx = a.fx

def consInts (vs : List (MVal 𝔼)) : List ℤ := vs.flatMap fun v => 3 :: v.ints

theorem ofList_ints (vs : List (MVal 𝔼)) : (MVal.ofList vs).ints = consInts vs ++ [2] := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [MVal.ofList, MVal.ints, consInts, ih]

theorem ofList_flds (vs : List (MVal 𝔼)) : (MVal.ofList vs).flds = fldsL vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [MVal.ofList, MVal.flds, fldsL, ih]

theorem emFor_loop {c nv n k : ℕ} {b : Blk} {a0 : A 𝔼} (f : ℕ → MVal 𝔼) (hc : 22 ≤ c)
    (hnv : c < nv) (hn : a0.v nv = (n : ℤ))
    (hb : ∀ j < n, ∀ a, Cst a → SameX c a0 a → a.v c = (j : ℤ) → EmV 𝔽 c b a (f j) k) :
    ∀ (d t : ℕ), t + d = n → ∀ a, Cst a → SameX c a0 a → a.v c = (t : ℤ) →
      ∀ di df : ℕ, a.v 8 = sA di → a.v 10 = sA df →
      RunA 𝔽 (Blk.whileLt c nv (emTag 3 ;; b ;; vadd c c 1)) a (d * (k + 6) + 2)
        (fun a' => Cst a' ∧ Wrote (c + 1) a a' di df (consInts ((List.range' t d).map f))
          (fldsL ((List.range' t d).map f))) := by
  intro d
  induction d with
  | zero =>
    intro t ht a ca sa hct di df hdi hdf
    refine whileA_exit ?_ ca ?_ (by omega)
    · rw [hct, sa.v nv (Or.inr hnv), hn]
      omega
    exact ⟨ca, by simpa [consInts] using hdi, by simpa [fldsL] using hdf, fun _ _ => rfl,
      by simp [consInts], by simp [fldsL], rfl, rfl, rfl, rfl⟩
  | succ d ih =>
    intro t ht a ca sa hct di df hdi hdf
    have htn : t < n := by omega
    have hlt : a.v c < a.v nv := by
      rw [hct, sa.v nv (Or.inr hnv), hn]; exact_mod_cast htn
    have hbody : Em 𝔽 c (emTag 3 ;; b) a ([3] ++ (f t).ints) ([] ++ (f t).flds) (3 + k) := by
      refine Em.seq ((emTag_em ca 3).mono (by omega) le_rfl) fun a1 c1 s1 => ?_
      refine hb t htn a1 c1 ?_ ((s1.v c (by omega) (by omega) (by omega)).trans hct)
      exact ⟨fun i hi => (s1.v i (by omega) (by omega) (by omega)).trans (sa.v i hi),
        s1.h.trans sa.h, s1.j.trans sa.j, s1.fh.trans sa.fh, s1.fx.trans sa.fx⟩
    have hl : (List.range' t (d + 1)).map f = f t :: (List.range' (t + 1) d).map f := by
      simp [List.range'_succ]
    rw [hl]
    have hstep : RunA 𝔽 (emTag 3 ;; b ;; vadd c c 1) a (k + 4) (fun a2 => Cst a2 ∧
        a2.v c = ((t + 1 : ℕ) : ℤ) ∧
        Wrote (c + 1) a a2 di df (3 :: (f t).ints) (f t).flds) := by
      have h3 : RunA 𝔽 (emTag 3) a 3 (fun a' => Cst a' ∧ Wrote 20 a a' di df [3] []) :=
        emTag_em ca 3 di df hdi hdf
      refine seqA' (k1 := 3) (k2 := k + 1) h3 ?_ (by omega)
      rintro a1 ⟨c1, w1⟩
      have hc1 : a1.v c = (t : ℤ) := (w1.v c (by omega)).trans hct
      have s1 : SameX c a0 a1 :=
        ⟨fun i hi => (w1.v i (by omega)).trans (sa.v i hi), w1.h.trans sa.h, w1.j.trans sa.j,
          w1.fh.trans sa.fh, w1.fx.trans sa.fx⟩
      refine seqA' (k1 := k) (k2 := 1) (hb t htn a1 c1 s1 hc1 _ _ w1.pi w1.pf) ?_ le_rfl
      rintro a2 ⟨c2, w2⟩
      have hc2 : a2.v c = (t : ℤ) := (w2.v c (Or.inr le_rfl)).trans hc1
      refine lastA (a' := a2.setv c ((t + 1 : ℕ) : ℤ)) rfl ?_ ?_
      · rw [e_vadd, hc2, c2.o]; rfl
      have e : ∀ i, i ≠ c → (a2.setv c ((t + 1 : ℕ) : ℤ)).v i = a2.v i :=
        fun i h => Function.update_of_ne h _ _
      refine ⟨c2.setv (by omega) _, by simp, ?_, ?_, fun i hi => ?_, ?_, ?_,
        w2.h.trans w1.h, w2.j.trans w1.j, w2.fh.trans w1.fh, w2.fx.trans w1.fx⟩
      · rw [e 8 (by omega), w2.pi]; congr 1; simp; omega
      · rw [e 10 (by omega), w2.pf]; simp
      · rw [e i (by omega), w2.v i (by omega), w1.v i (by omega)]
      · show a2.s = _
        rw [w2.s, w1.s, wr_append]; rfl
      · show a2.fs = _
        rw [w2.fs, w1.fs, wr_append]; rfl
    refine whileA_step (k1 := k + 4) (k2 := d * (k + 6) + 2) hlt ?_ (by
      rw [Nat.succ_mul]; omega)
    refine hstep.mono le_rfl ?_
    rintro a2 ⟨c2, hc2, w2⟩
    have s2 : SameX c a0 a2 :=
      ⟨fun i hi => (w2.v i (by omega)).trans (sa.v i hi), w2.h.trans sa.h,
        w2.j.trans sa.j, w2.fh.trans sa.fh, w2.fx.trans sa.fx⟩
    refine ⟨c2, (ih (t + 1) (by omega) a2 c2 s2 hc2 _ _ w2.pi w2.pf).mono le_rfl ?_⟩
    rintro a3 ⟨c3, w3⟩
    have el : consInts (f t :: (List.range' (t + 1) d).map f)
        = (3 :: (f t).ints) ++ consInts ((List.range' (t + 1) d).map f) := by
      simp [consInts]
    have ef : fldsL (f t :: (List.range' (t + 1) d).map f)
        = (f t).flds ++ fldsL ((List.range' (t + 1) d).map f) := by
      simp [fldsL]
    refine ⟨c3, ?_, ?_, fun i hi => (w3.v i hi).trans (w2.v i hi), ?_, ?_, w3.h.trans w2.h,
      w3.j.trans w2.j, w3.fh.trans w2.fh, w3.fx.trans w2.fx⟩
    · rw [w3.pi, el, List.length_append, Nat.add_assoc]
    · rw [w3.pf, ef, List.length_append, Nat.add_assoc]
    · rw [w3.s, w2.s, wr_append, el]
    · rw [w3.fs, w2.fs, wr_append, ef]

theorem emFor_em {c nv n k : ℕ} {b : Blk} {a : A 𝔼} (f : ℕ → MVal 𝔼) (ca : Cst a) (hc : 22 ≤ c)
    (hnv : c < nv) (hn : a.v nv = (n : ℤ))
    (hb : ∀ j < n, ∀ a', Cst a' → SameX c a a' → a'.v c = (j : ℤ) → EmV 𝔽 c b a' (f j) k) :
    EmV 𝔽 (c + 1) (emFor c nv b) a (MVal.ofList ((List.range n).map f)) (n * (k + 6) + 8) := by
  intro di df hdi hdf
  unfold emFor
  refine stepA (k := n * (k + 6) + 7) (a' := a.setv c 0) rfl (e_vconst a c 0) ?_
  have c0 : Cst (a.setv c 0) := ca.setv (by omega) _
  have e0 : ∀ i, i ≠ c → (a.setv c 0).v i = a.v i := fun i h => Function.update_of_ne h _ _
  have s0 : SameX c a (a.setv c 0) :=
    ⟨fun i hi => e0 i (by omega), rfl, rfl, rfl, rfl⟩
  refine seqA' (k1 := n * (k + 6) + 2) (k2 := 3)
    (emFor_loop (𝔽 := 𝔽) (a0 := a) f hc hnv hn hb n 0 (by omega) _ c0 s0 (by simp) di df
      ((e0 8 (by omega)).trans hdi) ((e0 10 (by omega)).trans hdf)) ?_ (by omega)
  rintro a1 ⟨c1, w1⟩
  refine ((emTag_em c1 2).mono (by omega : 20 ≤ c + 1) le_rfl _ _ w1.pi w1.pf).mono le_rfl ?_
  rintro a2 ⟨c2, w2⟩
  have er : List.range' 0 n = List.range n := (List.range_eq_range' (n := n)).symm
  rw [er] at w1 w2
  refine ⟨c2, ?_, ?_, fun i hi => (w2.v i hi).trans ((w1.v i hi).trans (e0 i (by omega))),
    ?_, ?_, w2.h.trans w1.h, w2.j.trans w1.j, w2.fh.trans w1.fh, w2.fx.trans w1.fx⟩
  · rw [w2.pi, ofList_ints, List.length_append, Nat.add_assoc]
  · rw [w2.pf, ofList_flds, List.length_nil, Nat.add_zero]
  · rw [w2.s, w1.s, wr_append, ofList_ints]
  · rw [w2.fs, w1.fs, wr_nil, ofList_flds]

theorem ofFn_eq_range_map {α : Type} {n : ℕ} (g : Fin n → α) (d : α) :
    List.ofFn g = (List.range n).map (fun j => if h : j < n then g ⟨j, h⟩ else d) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h : i < n := by simpa using h1
  simp [h]

end RoundOptVSS.Supplement.DevLC
end

section
/-! The serialisers of the inputs of `Out` and `Search`, and the two subroutine calls. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-- `d := base + 4c`. -/
def idx (d base c : ℕ) : Blk := vadd d c c ;; vadd d d d ;; vadd d base d

theorem idx_run {a : A 𝔼} (hc : Cst a) {d base c x j : ℕ} (hd : 3 ≤ d) (hbd : base ≠ d)
    (hb : a.v base = hA x) (hj : a.v c = (j : ℤ)) :
    RunA 𝔽 (idx d base c) a 3 (fun a' => a' = a.setv d (hA (x + j))) := by
  unfold idx
  refine stepA (k := 2) (a' := a.setv d ((j : ℤ) + j)) rfl (by rw [e_vadd, hj]) ?_
  refine stepA (k := 1) (a' := a.setv d ((j : ℤ) + j + ((j : ℤ) + j))) rfl ?_ ?_
  · rw [e_vadd, setv_setv]; simp
  refine lastA (a' := a.setv d (hA (x + j))) rfl ?_ rfl
  rw [e_vadd, setv_setv]
  have e : (a.setv d ((j : ℤ) + j + ((j : ℤ) + j))).v base = hA x := by
    show Function.update a.v d _ base = _
    rw [Function.update_of_ne hbd]; exact hb
  rw [e, hA_add]
  simp
  congr 2
  ring

theorem Em.nav {L k1 k2 k : ℕ} {p b : Blk} {a : A 𝔼} {li : List ℤ} {lf : List 𝔼}
    {Q : A 𝔼 → Prop} (hL : 24 ≤ L)
    (hp : RunA 𝔽 p a k1 (fun a1 => Cst a1 ∧ Nav a a1 ∧ Q a1))
    (h : ∀ a1, Cst a1 → Nav a a1 → Q a1 → Em 𝔽 L b a1 li lf k2) (hk : k1 + k2 ≤ k) :
    Em 𝔽 L (p ;; b) a li lf k := by
  intro di df hd hf
  refine seqA' (hp) ?_ hk
  rintro a1 ⟨c1, n1, q⟩
  have e8 : a1.v 8 = sA di := (n1.v 8 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans hd
  have e10 : a1.v 10 = sA df := (n1.v 10 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans hf
  refine (h a1 c1 n1 q di df e8 e10).mono le_rfl ?_
  rintro a2 ⟨c2, w⟩
  have kp : Keep L a a1 := n1.keep hL
  exact ⟨c2, w.pi, w.pf, fun i hi => (w.v i hi).trans (kp.v i hi), kp.s ▸ w.s, kp.fs ▸ w.fs,
    w.h.trans kp.h, w.j.trans kp.j, w.fh.trans kp.fh, w.fx.trans kp.fx⟩

theorem Em.seq' {L1 L : ℕ} (hL : L1 ≤ L) {b1 b2 : Blk} {a : A 𝔼} {l1 l2 : List ℤ}
    {f1 f2 : List 𝔼} {k1 k2 : ℕ} (h1 : Em 𝔽 L1 b1 a l1 f1 k1)
    (h2 : ∀ a1, Cst a1 → Same L1 a a1 → Em 𝔽 L b2 a1 l2 f2 k2) :
    Em 𝔽 L (b1 ;; b2) a (l1 ++ l2) (f1 ++ f2) (k1 + k2) := by
  intro di df hd hf
  refine seqA (h1 di df hd hf) ?_
  rintro a1 ⟨c1, w1⟩
  refine (h2 a1 c1 w1.same _ _ w1.pi w1.pf).mono le_rfl ?_
  rintro a2 ⟨c2, w2⟩
  refine ⟨c2, ?_, ?_, fun i hi => (w2.v i hi).trans (w1.v i (by omega)), ?_, ?_,
    w2.h.trans w1.h, w2.j.trans w1.j, w2.fh.trans w1.fh, w2.fx.trans w1.fx⟩
  · rw [w2.pi, List.length_append, Nat.add_assoc]
  · rw [w2.pf, List.length_append, Nat.add_assoc]
  · rw [w2.s, w1.s, wr_append]
  · rw [w2.fs, w1.fs, wr_append]

theorem emv_some' {L k : ℕ} {b : Blk} {a : A 𝔼} {u : MVal 𝔼} (hc : Cst a) (hL : 20 ≤ L)
    (h : ∀ a1, Cst a1 → Same 20 a a1 → EmV 𝔽 L b a1 u k) :
    EmV 𝔽 L (emOptSome b) a (optV (some u)) (k + 9) := by
  have key : Em 𝔽 L (emTag 3 ;; emLit 1 ;; b) a ([3] ++ (([0] ++ [1]) ++ u.ints))
      ([] ++ (([] ++ []) ++ u.flds)) (3 + ((3 + 3) + k)) := by
    refine Em.seq' hL (emTag_em hc 3) fun a1 c1 s1 => ?_
    have lit : Em 𝔽 20 (emLit 1) a1 ([0] ++ [1]) ([] ++ []) (3 + 3) :=
      Em.seq (emTag_em c1 0) fun a2 c2 _ => emTag_em c2 1
    intro di df hd hf
    refine seqA (lit di df hd hf) ?_
    rintro a2 ⟨c2, w⟩
    have s2 : Same 20 a a2 :=
      ⟨fun i p q r => (w.v i p).trans (s1.v i p q r), w.h.trans s1.h, w.j.trans s1.j,
        w.fh.trans s1.fh, w.fx.trans s1.fx⟩
    refine (h a2 c2 s2 _ _ w.pi w.pf).mono le_rfl ?_
    rintro a3 ⟨c3, w2⟩
    refine ⟨c3, ?_, ?_, fun i hi => (w2.v i hi).trans (w.v i (by omega)), ?_, ?_,
      w2.h.trans w.h, w2.j.trans w.j, w2.fh.trans w.fh, w2.fx.trans w.fx⟩
    · rw [w2.pi]; congr 1; simp; omega
    · rw [w2.pf]; congr 1
    · rw [w2.s, w.s, wr_append]
    · rw [w2.fs, w.fs, wr_append]
  have e : emOptSome b = (emTag 3 ;; emLit 1 ;; b) := rfl
  rw [e]
  exact key.cast (by simp [optV, MVal.ints]) (by simp [optV, MVal.flds]) (by omega)

/-! ## The environment -/

/-- Constants and globals, preserved by every serialiser. -/
structure Env (HI FHI : ℕ) (D : Data 𝔼) (a : A 𝔼) : Prop where
  c : Cst a
  g : Gl HI FHI D a

theorem Env.same {HI FHI L : ℕ} {D : Data 𝔼} {a a' : A 𝔼} (E : Env HI FHI D a) (c : Cst a')
    (s : Same L a a') (hL : L ≤ 100) : Env HI FHI D a' :=
  ⟨c, E.g.agr ⟨fun x _ => by rw [s.h], fun y _ => by rw [s.fh],
    fun g h1 _ => s.v g (Or.inr (by omega)) (by omega) (by omega)⟩⟩

theorem Env.nav {HI FHI : ℕ} {D : Data 𝔼} {a a' : A 𝔼} (E : Env HI FHI D a) (n : Nav a a') :
    Env HI FHI D a' :=
  ⟨n.cst E.c, E.g.agr ⟨fun x _ => by rw [n.h], fun y _ => by rw [n.fh],
    fun g h1 _ => n.v g (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega)⟩⟩

/-! ## Vectors -/

def emVecBody : Blk := emTag 3 ;; emTag 1 ;; emFld 25 ;; vadd 25 25 2

theorem emVecLoop (l : List 𝔼) : ∀ (a : A 𝔼) (y di df : ℕ), Cst a → a.v 25 = hA y →
    a.v 24 = hA (y + l.length) → a.v 8 = sA di → a.v 10 = sA df → Seg a.fh y l →
    RunA 𝔽 (Blk.whileLt 25 24 emVecBody) a (l.length * 12 + 2) (fun a' => Cst a' ∧
      Wrote 30 a a' di df (consInts (l.map MVal.fld)) l) := by
  induction l with
  | nil =>
    intro a y di df hc h25 h24 h8 h10 _
    refine whileA_exit ?_ hc ?_ (by omega)
    · rw [h25, h24]; simp
    exact ⟨hc, by simpa [consInts] using h8, by simpa using h10, fun _ _ => rfl,
      by simp [consInts], by simp, rfl, rfl, rfl, rfl⟩
  | cons x l ih =>
    intro a y di df hc h25 h24 h8 h10 hs
    rw [seg_cons] at hs
    have hlt : a.v 25 < a.v 24 := by rw [h25, h24, hA_lt]; simp
    have hstep : RunA 𝔽 emVecBody a 10 (fun a2 => Cst a2 ∧ a2.v 25 = hA (y + 1) ∧
        a2.v 24 = a.v 24 ∧ Wrote 30 a a2 di df [3, 1] [x]) := by
      have e1 : Em 𝔽 20 (emTag 3 ;; emTag 1 ;; emFld 25) a ([3] ++ ([1] ++ []))
          ([] ++ ([] ++ [x])) (3 + (3 + 3)) := by
        refine Em.seq (emTag_em hc 3) fun a1 c1 s1 => ?_
        refine Em.seq (emTag_em c1 1) fun a2 c2 s2 => ?_
        have h25' : a2.v 25 = hA y := by
          rw [s2.v 25 (by omega) (by omega) (by omega), s1.v 25 (by omega) (by omega) (by omega)]
          exact h25
        have ex : a2.fh y = x := by rw [s2.fh, s1.fh]; exact hs.1
        exact (emFld_em c2 25 y h25').cast rfl (by rw [ex]) le_rfl
      intro P base hP
      have : RunA 𝔽 ((emTag 3 ;; emTag 1 ;; emFld 25) ;; vadd 25 25 2) a 10
          (fun a2 => Cst a2 ∧ a2.v 25 = hA (y + 1) ∧ a2.v 24 = a.v 24 ∧
            Wrote 30 a a2 di df [3, 1] [x]) := by
        refine seqA' (k1 := 9) (k2 := 1) (e1 di df h8 h10) ?_ le_rfl
        rintro a1 ⟨c1, w1⟩
        have h25' : a1.v 25 = hA y := (w1.v 25 (by omega)).trans h25
        refine lastA (a' := a1.setv 25 (hA (y + 1))) rfl ?_ ?_
        · rw [e_vadd, h25', c1.f, hA_succ]
        have e : ∀ i, i ≠ 25 → (a1.setv 25 (hA (y + 1))).v i = a1.v i :=
          fun i h => Function.update_of_ne h _ _
        refine ⟨c1.setv (by omega) _, by simp, (e 24 (by omega)).trans (w1.v 24 (by omega)),
          ?_, ?_, fun i hi => (e i (by omega)).trans (w1.v i (by omega)), w1.s, w1.fs, w1.h,
          w1.j, w1.fh, w1.fx⟩
        · rw [e 8 (by omega), w1.pi]; rfl
        · rw [e 10 (by omega), w1.pf]; rfl
      have eb : ((emTag 3 ;; emTag 1 ;; emFld 25) ;; vadd 25 25 2).code base
          = emVecBody.code base := by
        simp [emVecBody, Blk.seq, Nat.add_assoc]
      have el : ((emTag 3 ;; emTag 1 ;; emFld 25) ;; vadd 25 25 2).len = emVecBody.len := by
        simp [emVecBody, Blk.seq, Nat.add_assoc]
      rw [← el]
      exact this P base (eb ▸ hP)
    refine whileA_step (k1 := 10) (k2 := l.length * 12 + 2) hlt ?_
      (by simp only [List.length_cons]; omega)
    refine hstep.mono le_rfl ?_
    rintro a2 ⟨c2, h25', h24', w2⟩
    refine ⟨c2, (ih a2 (y + 1) _ _ c2 h25' ?_ w2.pi w2.pf (w2.fh ▸ hs.2)).mono le_rfl ?_⟩
    · rw [h24', h24]; congr 1; simp only [List.length_cons]; omega
    rintro a3 ⟨c3, w3⟩
    have el : consInts ((x :: l).map MVal.fld) = [3, 1] ++ consInts (l.map MVal.fld) := by
      simp [consInts, MVal.ints]
    have ef : x :: l = [x] ++ l := rfl
    refine ⟨c3, ?_, ?_, fun i hi => (w3.v i hi).trans (w2.v i hi), ?_, ?_, w3.h.trans w2.h,
      w3.j.trans w2.j, w3.fh.trans w2.fh, w3.fx.trans w2.fx⟩
    · rw [w3.pi, el, List.length_append, Nat.add_assoc]
    · rw [w3.pf, ef, List.length_append, Nat.add_assoc]
    · rw [w3.s, w2.s, wr_append, el]
    · rw [w3.fs, w2.fs, wr_append, ef]

/-- Emit the vector of length `v 105` starting at the field address in variable `25`. -/
def emVec : Blk :=
  vadd 24 105 105 ;; vadd 24 24 24 ;; vadd 24 25 24 ;; Blk.whileLt 25 24 emVecBody ;; emTag 2

theorem flV_ints (l : List 𝔼) : (flV l).ints = consInts (l.map MVal.fld) ++ [2] :=
  ofList_ints _

theorem flV_flds (l : List 𝔼) : (flV l).flds = l := by
  unfold flV
  rw [ofList_flds]
  induction l with
  | nil => rfl
  | cons x l ih => simp [fldsL, MVal.flds] at ih ⊢; exact ih

theorem emVec_em {a : A 𝔼} (hc : Cst a) {y ℓ W : ℕ} (h25 : a.v 25 = hA y)
    (h105 : a.v 105 = (ℓ : ℤ)) (v : Fin ℓ → 𝔼) (hv : ∀ r : Fin ℓ, a.fh (y + r) = v r)
    (hℓ : ℓ ≤ W) : EmV 𝔽 30 emVec a (flV (List.ofFn v)) (12 * W + 8) := by
  intro di df hd hf
  unfold emVec
  refine stepA (k := 12 * W + 7) (a' := a.setv 24 ((ℓ : ℤ) + ℓ)) rfl
    (by rw [e_vadd, h105]) ?_
  refine stepA (k := 12 * W + 6) (a' := a.setv 24 ((ℓ : ℤ) + ℓ + ((ℓ : ℤ) + ℓ))) rfl
    (by rw [e_vadd, setv_setv]; simp) ?_
  have eA : hA (y + ℓ) = hA y + ((ℓ : ℤ) + ℓ + ((ℓ : ℤ) + ℓ)) := by rw [hA_add]; ring
  refine stepA (k := 12 * W + 5) (a' := a.setv 24 (hA (y + ℓ))) rfl
    (by rw [e_vadd, setv_setv, eA]; simp [h25]) ?_
  set a1 := a.setv 24 (hA (y + ℓ)) with ha1
  have e : ∀ i, i ≠ 24 → a1.v i = a.v i := fun i h => Function.update_of_ne h _ _
  have c1 : Cst a1 := hc.setv (by omega) _
  have hs : Seg a1.fh y (List.ofFn v) := by
    intro r hr
    have hr' : r < ℓ := by simpa using hr
    rw [List.getElem_ofFn]
    exact hv ⟨r, hr'⟩
  have loop := emVecLoop (𝔽 := 𝔽) (List.ofFn v) a1 y di df c1 ((e 25 (by omega)).trans h25)
    (by simp [ha1]) ((e 8 (by omega)).trans hd) ((e 10 (by omega)).trans hf) hs
  rw [List.length_ofFn] at loop
  refine seqA' (k1 := ℓ * 12 + 2) (k2 := 3) loop ?_ (by omega)
  rintro a2 ⟨c2, w1⟩
  refine ((emTag_em c2 2).mono (by omega : 20 ≤ 30) le_rfl _ _ w1.pi w1.pf).mono le_rfl ?_
  rintro a3 ⟨c3, w2⟩
  refine ⟨c3, ?_, ?_, fun i hi => (w2.v i hi).trans ((w1.v i hi).trans (e i (by omega))),
    ?_, ?_, w2.h.trans w1.h, w2.j.trans w1.j, w2.fh.trans w1.fh, w2.fx.trans w1.fx⟩
  · rw [w2.pi, flV_ints, List.length_append, Nat.add_assoc]
  · rw [w2.pf, flV_flds, List.length_nil, Nat.add_zero]
  · rw [w2.s, w1.s, wr_append, flV_ints]
  · rw [w2.fs, w1.fs, wr_nil, flV_flds]

/-! ## The key list -/

/-- The key table: flags at the base in variable `120`, field pointers at the base in `121`. -/
def KeyTab (HI : ℕ) {n ℓ : ℕ} (a : A 𝔼) (K : KeyT 𝔼 n ℓ) : Prop :=
  ∃ kf kp : ℕ, HI ≤ kf ∧ HI ≤ kp ∧ a.v 120 = hA kf ∧ a.v 121 = hA kp ∧
    ∀ j : Fin n, (K j = none ∧ a.h (kf + j) = 0) ∨
      ∃ v y, K j = some v ∧ a.h (kf + j) = 1 ∧ a.h (kp + j) = hA y ∧
        ∀ r : Fin ℓ, a.fh (y + r) = v r

theorem KeyTab.congr {HI n ℓ : ℕ} {a a' : A 𝔼} {K : KeyT 𝔼 n ℓ} (T : KeyTab HI a K)
    (h120 : a'.v 120 = a.v 120) (h121 : a'.v 121 = a.v 121) (hh : a'.h = a.h)
    (hf : a'.fh = a.fh) : KeyTab HI a' K := by
  unfold KeyTab at *
  rw [h120, h121, hh, hf]
  exact T

theorem KeyTab.same {HI n ℓ L : ℕ} {a a' : A 𝔼} {K : KeyT 𝔼 n ℓ} (T : KeyTab HI a K)
    (s : Same L a a') (hL : L ≤ 100) : KeyTab HI a' K :=
  T.congr (s.v 120 (Or.inr (by omega)) (by omega) (by omega))
    (s.v 121 (Or.inr (by omega)) (by omega) (by omega)) s.h s.fh

def keyBody : Blk :=
  idx 26 120 30 ;; vload 27 26 ;;
    Blk.ifLt 0 27 (idx 26 121 30 ;; vload 25 26 ;; emOptSome emVec) emOptNone

def emKeys : Blk := emFor 30 107 keyBody

theorem emKeys_em {HI FHI W : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    {K : KeyT 𝔼 D.n D.ℓ} (T : KeyTab HI a K) :
    EmV 𝔽 31 emKeys a (D.keyV K) (W * (12 * W + 40) + 8) := by
  have hv : D.keyV K = MVal.ofList ((List.range D.n).map fun j =>
      if h : j < D.n then optV ((K ⟨j, h⟩).map fun v => flV (List.ofFn v)) else .nil) := by
    unfold Data.keyV
    rw [ofFn_eq_range_map _ .nil]
  rw [hv]
  have hbody : ∀ j < D.n, ∀ a', Cst a' → SameX 30 a a' → a'.v 30 = (j : ℤ) →
      EmV 𝔽 30 keyBody a' (if h : j < D.n then optV ((K ⟨j, h⟩).map fun v => flV (List.ofFn v))
        else .nil) (12 * W + 34) := by
    intro j hj a' c' s' h30
    rw [dif_pos hj]
    obtain ⟨kf, kp, _, _, h120, h121, hT⟩ := T
    have h120' : a'.v 120 = hA kf := (s'.v 120 (Or.inr (by omega))).trans h120
    have h121' : a'.v 121 = hA kp := (s'.v 121 (Or.inr (by omega))).trans h121
    have h105 : a'.v 105 = (D.ℓ : ℤ) := (s'.v 105 (Or.inr (by omega))).trans E.g.ell
    intro di df hd hf
    unfold keyBody
    refine seqA' (k1 := 3) (k2 := 12 * W + 31)
      (idx_run c' (d := 26) (by omega) (by omega) h120' h30) ?_ (by omega)
    rintro a1 rfl
    set a1 := a'.setv 26 (hA (kf + j)) with ha1
    have c1 : Cst a1 := c'.setv (by omega) _
    set fl : ℤ := a'.h (kf + j) with hfl
    refine stepA (k := 12 * W + 30) (a' := a1.setv 27 fl) rfl
      (e_hload a1 27 26 (k := kf + j) (by simp [ha1])) ?_ |>.mono (by omega) fun _ h => h
    set a2 := a1.setv 27 fl with ha2
    have c2 : Cst a2 := c1.setv (by omega) _
    have e2 : ∀ i, i ≠ 26 → i ≠ 27 → a2.v i = a'.v i := by
      intro i p q
      simp [ha2, ha1, Function.update_apply, p, q]
    have k2 : Keep 30 a' a2 :=
      ((Keep.rfl' 30 a').setv (d := 26) (by omega) (by omega) _).setv (by omega) (by omega) _
    have h27 : a2.v 27 = fl := by simp [ha2]
    have finish : ∀ (b : Blk) (u : MVal 𝔼) (k : ℕ), EmV 𝔽 30 b a2 u k →
        RunA 𝔽 b a2 k (fun a'' => Cst a'' ∧ Wrote 30 a' a'' di df u.ints u.flds) := by
      intro b u k h
      refine (h di df ((e2 8 (by omega) (by omega)).trans hd)
        ((e2 10 (by omega) (by omega)).trans hf)).mono le_rfl ?_
      rintro a3 ⟨c3, w⟩
      exact ⟨c3, w.pi, w.pf, fun i hi => (w.v i hi).trans (k2.v i hi), k2.s ▸ w.s,
        k2.fs ▸ w.fs, w.h.trans k2.h, w.j.trans k2.j, w.fh.trans k2.fh, w.fx.trans k2.fx⟩
    refine (ifA (k := 12 * W + 28) ?_ ?_).mono (by omega) fun _ h => h
    · intro hlt
      rw [c2.z, h27] at hlt
      rcases hT ⟨j, hj⟩ with ⟨_, h0⟩ | ⟨v, y, hK, _, hy, hvec⟩
      · exfalso
        have e : fl = 0 := by rw [hfl, s'.h]; exact h0
        have := h27
        omega
      rw [hK]
      have h30' : a2.v 30 = (j : ℤ) := (e2 30 (by omega) (by omega)).trans h30
      have h121'' : a2.v 121 = hA kp := (e2 121 (by omega) (by omega)).trans h121'
      refine seqA' (k1 := 3) (k2 := 12 * W + 22)
        (idx_run c2 (d := 26) (by omega) (by omega) h121'' h30') ?_ (by omega)
      rintro a3 rfl
      set a3 := a2.setv 26 (hA (kp + j)) with ha3
      have c3 : Cst a3 := c2.setv (by omega) _
      have ey : a3.h (kp + j) = hA y := by
        show a'.h (kp + j) = _
        rw [s'.h]; exact hy
      refine stepA (k := 12 * W + 21) (a' := a3.setv 25 (hA y)) rfl
        (ey ▸ e_hload a3 25 26 (k := kp + j) (by simp [ha3])) ?_ |>.mono (by omega)
          fun _ h => h
      set a4 := a3.setv 25 (hA y) with ha4
      have c4 : Cst a4 := c3.setv (by omega) _
      have k4 : Keep 30 a' a4 :=
        (k2.setv (d := 26) (by omega) (by omega) _).setv (d := 25) (by omega) (by omega) _
      have h8 : a4.v 8 = sA di := by
        simp [ha4, ha3, ha2, ha1, Function.update_apply, hd]
      have h10 : a4.v 10 = sA df := by
        simp [ha4, ha3, ha2, ha1, Function.update_apply, hf]
      have em : EmV 𝔽 30 (emOptSome emVec) a4 (optV (some (flV (List.ofFn v))))
          (12 * W + 8 + 9) := by
        refine emv_some' c4 (by omega) fun a5 c5 s5 => ?_
        refine emVec_em c5 (y := y) ?_ ?_ v ?_ S.ell
        · rw [s5.v 25 (by omega) (by omega) (by omega)]; simp [ha4]
        · rw [s5.v 105 (Or.inr (by omega)) (by omega) (by omega)]
          simp [ha4, ha3, ha2, ha1, Function.update_apply, h105]
        · intro r
          rw [s5.fh]
          show a'.fh (y + r) = v r
          rw [s'.fh]; exact hvec r
      refine (em di df h8 h10).mono (by omega) ?_
      rintro a5 ⟨c5, w⟩
      exact ⟨c5, w.pi, w.pf, fun i hi => (w.v i hi).trans (k4.v i hi), k4.s ▸ w.s,
        k4.fs ▸ w.fs, w.h.trans k4.h, w.j.trans k4.j, w.fh.trans k4.fh, w.fx.trans k4.fx⟩
    · intro hlt
      rw [c2.z, h27] at hlt
      rcases hT ⟨j, hj⟩ with ⟨hK, _⟩ | ⟨v, y, _, h1, _, _⟩
      swap
      · exfalso
        have e : fl = 1 := by rw [hfl, s'.h]; exact h1
        have := h27
        omega
      rw [hK]
      have em : EmV 𝔽 30 emOptNone a2 (optV (none : Option (MVal 𝔼))) 6 :=
        (emv_lit c2 0).mono (by omega) le_rfl
      refine (finish _ _ _ em).mono (by omega) ?_
      rintro a3 ⟨c3, w⟩
      exact ⟨c3, c3, w⟩
  refine (emFor_em (𝔽 := 𝔽) (c := 30) (nv := 107) (n := D.n) (k := 12 * W + 34) _ E.c
    (by omega) (by omega) E.g.n hbody).mono le_rfl ?_
  have : D.n * (12 * W + 34 + 6) ≤ W * (12 * W + 40) := Nat.mul_le_mul S.n (by omega)
  omega

/-! ## The openings list -/

/-- Flag `23 :=` whether the opening of instance `v av` sent by party `v 30` exists; if so the
cursor points at it. -/
def findOpen (av : ℕ) : Blk :=
  vconst 23 0 ;; load 114 ;; seek 30 ;; peek2 ;;
    Blk.ifLt 14 15
      (car ;; peek2 ;;
        Blk.ifLt 14 15
          (cdr ;; cdr ;; cdr ;; car ;; seek av ;; peek2 ;;
            Blk.ifLt 14 15 (car ;; vconst 23 1) Blk.skip)
          Blk.skip)
      Blk.skip

def FoundO (D : Data 𝔼) (a j : ℕ) (b : A 𝔼) : Prop :=
  match D.tau a j with
  | none => b.v 23 = 0
  | some u => b.v 23 = 1 ∧ Pt b u

/-- The cost of one navigation step. -/
abbrev sk (W : ℕ) : ℕ := W * (16 * W + 11) + 4

theorem findOpen_run {HI FHI W : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    {av i j : ℕ} (hav : 40 ≤ av) (hi : a.v av = (i : ℤ)) (hiW : i ≤ W)
    (h30 : a.v 30 = (j : ℤ)) (hj : j < D.n) :
    RunA 𝔽 (findOpen av) a (2 * sk W + 48 * W + 40) (fun b => Cst b ∧ Nav a b ∧
      FoundO D i j b) := by
  unfold findOpen
  have hW := S.w
  have hjW : j ≤ W := by have := S.n; omega
  refine stepA (k := 2 * sk W + 48 * W + 39) (a' := a.setv 23 0) rfl (e_vconst a 23 0) ?_
  set a0 := a.setv 23 0 with ha0
  have c0 : Cst a0 := E.c.setv (by omega) _
  have n0 : Nav a a0 := (Nav.rfl' a).setv (by omega) _
  have E0 := E.nav n0
  have h23 : a0.v 23 = 0 := by simp [ha0]
  refine seqA' (k1 := 2) (k2 := 2 * sk W + 48 * W + 37)
    (Q1 := fun a1 => Cst a1 ∧ Nav a a1 ∧ Pt a1 (MVal.ofList D.recL) ∧ a1.v 23 = 0) ?_ ?_
    (by omega)
  · refine (load_run c0 (g := 114) (by omega) E0.g.rec_.gp).mono le_rfl ?_
    rintro a1 ⟨c1, k1, p1⟩
    exact ⟨c1, n0.trans k1.nav, p1, (k1.v 23 (by omega)).trans h23⟩
  rintro a1 ⟨c1, n1, p1, h23a⟩
  have h30' : a1.v 30 = (j : ℤ) := (n1.v 30 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans h30
  refine seqA' (k1 := sk W) (k2 := sk W + 48 * W + 37)
    (Q1 := fun a2 => Cst a2 ∧ Nav a a2 ∧ Pt a2 (MVal.ofList (D.recL.drop j)) ∧ a2.v 23 = 0)
    ?_ ?_ (by unfold sk; omega)
  · refine (seek_run c1 p1 (kv := 30) (by omega) h30').mono ?_ ?_
    · have : 16 * lz (MVal.ofList D.recL) + 11 ≤ 16 * W + 11 := by have := S.recL; omega
      exact Nat.add_le_add_right (Nat.mul_le_mul hjW this) 4
    rintro a2 ⟨c2, k2, p2, f2⟩
    refine ⟨c2, n1.trans ?_, p2, (k2.v 23 (by omega)).trans h23a⟩
    refine ⟨fun q h p1 p2 p3 _ _ => ?_, k2.s, k2.h, k2.j, k2.fs, k2.fh, k2.fx⟩
    rcases h with h | h
    · exact k2.v q (Or.inl h)
    · exact f2 q h p1 p2 p3
  rintro a2 ⟨c2, n2, p2, h23b⟩
  refine seqA' (k1 := 2) (k2 := sk W + 48 * W + 35)
    (Q1 := fun a3 => Cst a3 ∧ Nav a a3 ∧ Pt a3 (MVal.ofList (D.recL.drop j)) ∧ a3.v 23 = 0 ∧
      a3.v 14 = 2 ∧ a3.v 15 = tagOf (MVal.ofList (D.recL.drop j))) ?_ ?_ (by omega)
  · refine (peek2_nav c2 p2).mono le_rfl ?_
    rintro a3 ⟨c3, k3, p3, e14, e15, h23'⟩
    refine ⟨c3, n2.trans k3, p3, ?_, e14, e15⟩
    exact h23'.trans h23b
  rintro a3 ⟨c3, n3, p3, h23c, e14, e15⟩
  -- no entry
  have none_case : ∀ (b : A 𝔼) (k : ℕ), Cst b → Nav a b → b.v 23 = 0 → D.tau i j = none →
      RunA 𝔽 Blk.skip b k (fun a' => Cst a' ∧ (Cst a' ∧ Nav a a' ∧ FoundO D i j a')) := by
    intro b k cb nb h23 ht
    refine skipA ⟨cb, cb, nb, ?_⟩
    unfold FoundO
    rw [ht]
    exact h23
  have hlen : D.recL.length = D.recs.length := by simp [Data.recL]
  refine (ifA (k := sk W + 48 * W + 33) ?_ ?_).mono (by omega) fun _ h => h
  swap
  · intro hn
    refine none_case a3 _ c3 n3 h23c ?_
    rw [e14, e15] at hn
    have : ¬ j < D.recs.length := by
      intro h
      rw [List.drop_eq_getElem_cons (hlen ▸ h)] at hn
      simp [MVal.ofList, tagOf] at hn
    unfold Data.tau
    rw [List.getElem?_eq_none (by omega)]
    rfl
  intro hyes
  rw [e14, e15] at hyes
  have hjl : j < D.recs.length := by
    by_contra h
    rw [List.drop_of_length_le (by omega)] at hyes
    simp [MVal.ofList, tagOf] at hyes
  have hjl' : j < D.recL.length := hlen ▸ hjl
  rw [List.drop_eq_getElem_cons hjl'] at p3
  have eel : D.recL[j] = optV (D.recs[j].map Rc.val) := by simp [Data.recL]
  rw [eel] at p3
  refine seqA' (k1 := 1) (k2 := sk W + 48 * W + 32) (car_run c3 (u := optV (D.recs[j].map
    Rc.val)) (w := MVal.ofList (D.recL.drop (j + 1))) p3) ?_ (by omega)
  rintro a4 ⟨c4, k4, p4⟩
  have n4 : Nav a a4 := n3.trans k4.nav
  have h23d : a4.v 23 = 0 := (k4.v 23 (by omega)).trans h23c
  refine seqA' (k1 := 2) (k2 := sk W + 48 * W + 30)
    (Q1 := fun a5 => Cst a5 ∧ Nav a a5 ∧ Pt a5 (optV (D.recs[j].map Rc.val)) ∧ a5.v 23 = 0 ∧
      a5.v 14 = 2 ∧ a5.v 15 = tagOf (optV (D.recs[j].map Rc.val))) ?_ ?_ (by omega)
  · refine (peek2_nav c4 p4).mono le_rfl ?_
    rintro a5 ⟨c5, k5, p5, e14', e15', h23'⟩
    refine ⟨c5, n4.trans k5, p5, ?_, e14', e15'⟩
    exact h23'.trans h23d
  rintro a5 ⟨c5, n5, p5, h23e, e14', e15'⟩
  refine (ifA (k := sk W + 48 * W + 28) ?_ ?_).mono (by omega) fun _ h => h
  swap
  · intro hn
    refine none_case a5 _ c5 n5 h23e ?_
    rw [e14', e15'] at hn
    unfold Data.tau
    rw [List.getElem?_eq_getElem hjl]
    cases hr : D.recs[j] with
    | none => rfl
    | some c => rw [hr] at hn; simp [optV, tagOf] at hn
  intro hsome
  rw [e14', e15'] at hsome
  obtain ⟨c, hr⟩ : ∃ c, D.recs[j] = some c := by
    cases hr : D.recs[j] with
    | none => rw [hr] at hsome; simp [optV, tagOf] at hsome
    | some c => exact ⟨c, rfl⟩
  have hrec : D.recs[j]? = some (some c) := by rw [List.getElem?_eq_getElem hjl, hr]
  have hlzc := S.rc hrec
  rw [hr] at p5
  have p5' : Pt a5 (.cons (.int 1) (.cons (MVal.ofList c.msgs) (.cons (flV c.dep)
      (.cons (MVal.ofList c.opens) (.cons (flV c.mask) .nil))))) := p5
  have hsz : lz (MVal.ofList c.msgs) + lz (flV c.dep) + lz (MVal.ofList c.opens) ≤ W := by
    simp only [Rc.val, MVal.ofList, lz_cons] at hlzc
    omega
  refine seqA' (k1 := 16 * 2 + 4) (k2 := sk W + 32 * W + 24)
    (cdr_run c5 p5') ?_ (by omega) |>.mono le_rfl fun _ h => h
  rintro a6 ⟨c6, k6, p6⟩
  refine seqA' (k1 := 16 * lz (MVal.ofList c.msgs) + 4)
    (k2 := sk W + 32 * W + 20 - 16 * lz (MVal.ofList c.msgs)) (cdr_run c6 p6) ?_ (by omega)
  rintro a7 ⟨c7, k7, p7⟩
  refine seqA' (k1 := 16 * lz (flV c.dep) + 4)
    (k2 := sk W + 32 * W + 16 - 16 * lz (MVal.ofList c.msgs) - 16 * lz (flV c.dep))
    (cdr_run c7 p7) ?_ (by omega)
  rintro a8 ⟨c8, k8, p8⟩
  refine seqA' (k1 := 1)
    (k2 := sk W + 6) (car_run c8 p8) ?_ (by omega)
  rintro a9 ⟨c9, k9, p9⟩
  have k59 : Keep 8 a5 a9 := ((k6.trans k7).trans k8).trans k9
  have n9 : Nav a a9 := n5.trans k59.nav
  have h23f : a9.v 23 = 0 := (k59.v 23 (by omega)).trans h23e
  have hav9 : a9.v av = (i : ℤ) := (n9.v av (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans hi
  refine seqA' (k1 := sk W) (k2 := 6)
    (Q1 := fun a10 => Cst a10 ∧ Nav a a10 ∧ Pt a10 (MVal.ofList (c.opens.drop i)) ∧
      a10.v 23 = 0) ?_ ?_ le_rfl
  · refine (seek_run c9 p9 (kv := av) (by omega) hav9).mono ?_ ?_
    · have : 16 * lz (MVal.ofList c.opens) + 11 ≤ 16 * W + 11 := by
        have := S.opens hrec; omega
      exact Nat.add_le_add_right (Nat.mul_le_mul hiW this) 4
    rintro a10 ⟨c10, k10, p10, f10⟩
    refine ⟨c10, n9.trans ?_, p10, (k10.v 23 (by omega)).trans h23f⟩
    refine ⟨fun q h p1 p2 p3 _ _ => ?_, k10.s, k10.h, k10.j, k10.fs, k10.fh, k10.fx⟩
    rcases h with h | h
    · exact k10.v q (Or.inl h)
    · exact f10 q h p1 p2 p3
  rintro a10 ⟨c10, n10, p10, h23g⟩
  refine seqA' (k1 := 2) (k2 := 4)
    (Q1 := fun a11 => Cst a11 ∧ Nav a a11 ∧ Pt a11 (MVal.ofList (c.opens.drop i)) ∧
      a11.v 23 = 0 ∧ a11.v 14 = 2 ∧ a11.v 15 = tagOf (MVal.ofList (c.opens.drop i))) ?_ ?_ le_rfl
  · refine (peek2_nav c10 p10).mono le_rfl ?_
    rintro a11 ⟨c11, k11, p11, e14'', e15'', h23'⟩
    refine ⟨c11, n10.trans k11, p11, ?_, e14'', e15''⟩
    exact h23'.trans h23g
  rintro a11 ⟨c11, n11, p11, h23h, e14'', e15''⟩
  have htau : D.tau i j = c.opens[i]? := by
    unfold Data.tau
    rw [hrec]
    rfl
  refine (ifA (k := 2) ?_ ?_)
  swap
  · intro hn
    refine none_case a11 _ c11 n11 h23h ?_
    rw [e14'', e15''] at hn
    rw [htau, List.getElem?_eq_none]
    by_contra h
    rw [List.drop_eq_getElem_cons (by omega)] at hn
    simp [MVal.ofList, tagOf] at hn
  intro hyes'
  rw [e14'', e15''] at hyes'
  have hil : i < c.opens.length := by
    by_contra h
    rw [List.drop_of_length_le (by omega)] at hyes'
    simp [MVal.ofList, tagOf] at hyes'
  rw [List.drop_eq_getElem_cons hil] at p11
  refine seqA' (k1 := 1) (k2 := 1) (car_run c11 (u := c.opens[i])
    (w := MVal.ofList (c.opens.drop (i + 1))) p11) ?_ le_rfl
  rintro a12 ⟨c12, k12, p12⟩
  refine lastA (a' := a12.setv 23 1) rfl (e_vconst a12 23 1) ?_
  have n13 : Nav a (a12.setv 23 1) := (n11.trans k12.nav).setv (by omega) _
  have c13 : Cst (a12.setv 23 1) := c12.setv (by omega) _
  have f : FoundO D i j (a12.setv 23 1) := by
    unfold FoundO
    rw [htau, List.getElem?_eq_getElem hil]
    exact ⟨by simp, p12.congr (by simp [Function.update_apply]) (by simp [Function.update_apply])
      rfl rfl⟩
  exact ⟨c13, n13, f⟩

theorem emTag_full {a : A 𝔼} (hc : Cst a) (c : ℤ) (di df : ℕ) (hd : a.v 8 = sA di)
    (hf : a.v 10 = sA df) :
    RunA 𝔽 (emTag c) a 3 (fun a' => Cst a' ∧ Wrote 20 a a' di df [c] [] ∧
      (∀ i, i ≠ 6 → i ≠ 8 → a'.v i = a.v i)) := by
  unfold emTag
  refine stepA (k := 2) (a' := a.setv 6 c) rfl (e_vconst a 6 c) ?_
  have h8 : (a.setv 6 c).v 8 = sA di := by simp [Function.update_apply, hd]
  refine stepA (k := 1)
    (a' := { a.setv 6 c with s := Function.update a.s di c }) rfl ?_ ?_
  · rw [e_sstore _ 8 6 h8]; simp
  refine lastA (a' := ({ a.setv 6 c with s := Function.update a.s di c }).setv 8 (sA (di + 1)))
    rfl ?_ ?_
  · rw [e_vadd]
    simp [Function.update_apply, hd, hc.f, sA_succ]
  have c1 : Cst (({ a.setv 6 c with s := Function.update a.s di c }).setv 8 (sA (di + 1))) :=
    ⟨by simp [Function.update_apply, hc.z], by simp [Function.update_apply, hc.o],
      by simp [Function.update_apply, hc.f]⟩
  have fr : ∀ i, i ≠ 6 → i ≠ 8 →
      (({ a.setv 6 c with s := Function.update a.s di c }).setv 8 (sA (di + 1))).v i = a.v i := by
    intro i p q
    simp [Function.update_apply, p, q]
  exact ⟨c1, ⟨by simp, by simp [Function.update_apply, hf],
    fun i hi => fr i (by omega) (by omega), by simp [wr_one], by simp, rfl, rfl, rfl, rfl⟩, fr⟩

/-- `some` of the value at the cursor. -/
theorem emv_someCopy {L W : ℕ} {a : A 𝔼} (hc : Cst a) (hL : 20 ≤ L) {u : MVal 𝔼} (h : Pt a u)
    (hW : lz u ≤ W) : EmV 𝔽 L (emOptSome copyVal) a (optV (some u)) (28 * W + 24) := by
  intro di df hd hf
  have e : emOptSome copyVal = (emTag 3 ;; (emTag 0 ;; emTag 1) ;; copyVal) := rfl
  rw [e]
  refine seqA' (k1 := 3) (k2 := 28 * W + 21) (emTag_full hc 3 di df hd hf) ?_ (by omega)
  rintro a1 ⟨c1, w1, f1⟩
  have two : RunA 𝔽 (emTag 0 ;; emTag 1) a1 6 (fun a3 => Cst a3 ∧
      Wrote 20 a1 a3 (di + 1) df [0, 1] [] ∧ (∀ i, i ≠ 6 → i ≠ 8 → a3.v i = a1.v i)) := by
    refine seqA' (k1 := 3) (k2 := 3) (emTag_full c1 0 (di + 1) df w1.pi
      (by simpa using w1.pf)) ?_ le_rfl
    rintro a2 ⟨c2, w2, f2⟩
    refine (emTag_full c2 1 (di + 1 + 1) df w2.pi (by simpa using w2.pf)).mono le_rfl ?_
    rintro a3 ⟨c3, w3, f3⟩
    refine ⟨c3, ⟨?_, ?_, fun i hi => (w3.v i hi).trans (w2.v i hi), ?_, ?_,
      w3.h.trans w2.h, w3.j.trans w2.j, w3.fh.trans w2.fh, w3.fx.trans w2.fx⟩,
      fun i p q => (f3 i p q).trans (f2 i p q)⟩
    · rw [w3.pi]; rfl
    · rw [w3.pf]
    · rw [w3.s, w2.s]
      exact wr_append _ _ [0] [1]
    · rw [w3.fs, w2.fs, wr_nil, wr_nil]
  refine seqA' (k1 := 6) (k2 := 28 * W + 15) two ?_ (by omega)
  rintro a3 ⟨c3, w3, f3⟩
  have p3 : Pt a3 u := h.congr ((f3 3 (by omega) (by omega)).trans (f1 3 (by omega) (by omega)))
    ((f3 4 (by omega) (by omega)).trans (f1 4 (by omega) (by omega)))
    (w3.h.trans w1.h) (w3.fh.trans w1.fh)
  refine (emv_copy (L := 20) c3 le_rfl p3 hW _ _ w3.pi w3.pf).mono le_rfl ?_
  rintro a4 ⟨c4, w4⟩
  refine ⟨c4, ?_, ?_, fun i hi => (w4.v i (by omega)).trans ((w3.v i (by omega)).trans
    (w1.v i (by omega))), ?_, ?_, w4.h.trans (w3.h.trans w1.h), w4.j.trans (w3.j.trans w1.j),
    w4.fh.trans (w3.fh.trans w1.fh), w4.fx.trans (w3.fx.trans w1.fx)⟩
  · rw [w4.pi]; congr 1; simp [optV, MVal.ints]; omega
  · rw [w4.pf]; congr 1
  · rw [w4.s, w3.s, w1.s, show di + 1 = di + [(3 : ℤ)].length from rfl, wr_append, wr_append]
    rfl
  · rw [w4.fs, w3.fs, w1.fs]
    simp [optV, MVal.flds]

/-- The list of the openings of instance `v av`. -/
def tauBody (av : ℕ) : Blk := findOpen av ;; Blk.ifLt 0 23 (emOptSome copyVal) emOptNone

def emTau (av : ℕ) : Blk := emFor 30 107 (tauBody av)

theorem emTau_em {HI FHI W av i : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    (hav : 40 ≤ av) (hav' : av < 100) (hi : a.v av = (i : ℤ)) (hiW : i ≤ W) :
    EmV 𝔽 31 (emTau av) a (D.tauV i) (W * (2 * sk W + 76 * W + 100) + 8) := by
  have hv : D.tauV i = MVal.ofList ((List.range D.n).map fun j => optV (D.tau i j)) := by
    unfold Data.tauV
    rw [ofFn_eq_range_map _ .nil]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [dif_pos (List.mem_range.1 hj)]
  rw [hv]
  have hbody : ∀ j < D.n, ∀ a', Cst a' → SameX 30 a a' → a'.v 30 = (j : ℤ) →
      EmV 𝔽 30 (tauBody av) a' (optV (D.tau i j)) (2 * sk W + 76 * W + 94) := by
    intro j hj a' c' s' h30
    have E' : Env HI FHI D a' :=
      ⟨c', E.g.agr ⟨fun x _ => by rw [s'.h], fun y _ => by rw [s'.fh],
        fun g h _ => s'.v g (Or.inr (by omega))⟩⟩
    have hi' : a'.v av = (i : ℤ) := (s'.v av (Or.inr (by omega))).trans hi
    unfold tauBody
    refine Em.nav (Q := FoundO D i j) (k1 := 2 * sk W + 48 * W + 40) (k2 := 28 * W + 26)
      (by omega) (findOpen_run E' S hav hi' hiW h30 hj) (fun a1 c1 n1 f => ?_) (by omega)
    unfold FoundO at f
    cases ht : D.tau i j with
    | none =>
      rw [ht] at f
      refine (Em.ite (k := 28 * W + 24) (fun h => ?_) (fun _ => ?_)).mono le_rfl (by omega)
      · rw [c1.z, f] at h; omega
      · exact (emv_lit c1 0).mono (by omega) (by omega)
    | some u =>
      rw [ht] at f
      obtain ⟨f1, f2⟩ := f
      refine (Em.ite (k := 28 * W + 24) (fun _ => ?_) (fun h => ?_)).mono le_rfl (by omega)
      · exact emv_someCopy c1 (by omega) f2 (S.tau ht)
      · rw [c1.z, f1] at h; omega
  refine (emFor_em (𝔽 := 𝔽) (c := 30) (nv := 107) (n := D.n)
    (k := 2 * sk W + 76 * W + 94) _ E.c (by omega) (by omega) E.g.n hbody).mono le_rfl ?_
  have : D.n * (2 * sk W + 76 * W + 94 + 6) ≤ W * (2 * sk W + 76 * W + 100) :=
    Nat.mul_le_mul S.n (by omega)
  omega

end RoundOptVSS.Supplement.DevLC
end


