-- Prove2me | solution 1 for SimpleOmega94.speedup_ram_p4c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:40:34.907213+00:00
-- url     : https://prove2.me/submissions/e4495646-76f8-463a-be9e-68c16ea1985e

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupRAMP4c

/-! ## Section 1: Execution Primitives & Packet Memory Helpers -/

private def progAt (prog : RAMProgram) (pc₀ : ℕ) (sub : RAMProgram) : Prop :=
  ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]

private def DetExec {w : ℕ} (prog : RAMProgram) (k : ℕ) (s₁ s₂ : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
    (fun s₁ s₂ => s₁ = s₂)
    (fun _ ih s₁ s₂ =>
      s₁.halted = false ∧
      (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
      ih (ramStep prog s₁ false).1 s₂) k s₁ s₂

private lemma progAt_split {prog p₁ p₂ : RAMProgram} {pc₀ : ℕ}
    (h : progAt prog pc₀ (p₁ ++ p₂)) :
    progAt prog pc₀ p₁ ∧ progAt prog (pc₀ + p₁.length) p₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h i (by simp; omega)
    simpa [List.getElem_append_left hi] using h1
  · have h2 := h (p₁.length + i) (by simp; omega)
    have hidx : pc₀ + (p₁.length + i) = pc₀ + p₁.length + i := by omega
    rw [hidx, List.getElem_append_right (by omega)] at h2
    simpa [Nat.add_sub_cancel_left] using h2

private lemma progAt_peel {prog p₁ p₂ : RAMProgram} {pc₀ len : ℕ}
    (h : progAt prog pc₀ (p₁ ++ p₂)) (hlen : p₁.length = len) :
    progAt prog pc₀ p₁ ∧ progAt prog (pc₀ + len) p₂ := by
  subst hlen; exact progAt_split h

private lemma progAt_cons_peel {prog : RAMProgram} {x : RAMInstr} {rest : RAMProgram} {pc₀ : ℕ}
    (h : progAt prog pc₀ (x :: rest)) :
    prog[pc₀]? = some x ∧ progAt prog (pc₀ + 1) rest := by
  have h1 : prog[pc₀]? = some x := by
    have h0 := h 0 (by simp)
    simpa only [add_zero, List.getElem_cons_zero] using h0
  have h2 : progAt prog (pc₀ + 1) rest := fun i hi => by
    have := h (i + 1) (by simp; omega)
    simpa [add_assoc, Nat.add_comm 1 i] using this
  exact ⟨h1, h2⟩

private lemma progAt_getElem? {prog sub : RAMProgram} {pc₀ i : ℕ}
    (h : progAt prog pc₀ sub) (hi : i < sub.length) (x : RAMInstr) (hx : sub[i] = x) :
    prog[pc₀ + i]? = some x := by
  rw [h i hi, hx]

private lemma DetExec.refl {w : ℕ} {prog : RAMProgram} (st : RAMState w) :
    DetExec prog 0 st st := rfl

private lemma DetExec.single {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    (hh : st.halted = false) (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) :
    DetExec prog 1 st (ramStep prog st false).1 :=
  ⟨hh, hng, rfl⟩

private lemma DetExec.trans {w : ℕ} {prog : RAMProgram} {k₁ k₂ : ℕ} {s₀ s₁ s₂ : RAMState w}
    (h₁ : DetExec prog k₁ s₀ s₁) (h₂ : DetExec prog k₂ s₁ s₂) :
    DetExec prog (k₁ + k₂) s₀ s₂ := by
  induction k₁ generalizing s₀ with
  | zero => change s₀ = s₁ at h₁; subst h₁; simpa using h₂
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h₁
    rw [show k + 1 + k₂ = (k + k₂) + 1 by omega]
    exact ⟨hh, hng, ih hrest⟩

private lemma bv_toNat_ofNat_lt {w a : ℕ} (ha : a < 2 ^ w) :
    (BitVec.ofNat w a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private lemma bv_ofNat_add {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private lemma bv_ofNat_sub {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt (by omega),
      bv_toNat_ofNat_lt (by omega)]
  have : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private def isPlainInstr : RAMInstr → Bool
  | .loadImm _ _ | .loadMem _ _ | .storeMem _ _
  | .add _ _ _ | .sub _ _ _ | .xor _ _ _ | .shl _ _ _ | .shr _ _ _ => true
  | _ => false

private def stepPlain {w : ℕ} (instr : RAMInstr) (st : RAMState w) : RAMState w :=
  match instr with
  | .loadImm d v => { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w v) }
  | .loadMem d a => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) }
  | .storeMem a s => { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) }
  | .add d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) }
  | .sub d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) }
  | .xor d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) }
  | .shl d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) }
  | .shr d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) }
  | _ => st

private def execPlain {w : ℕ} (L : RAMProgram) (st : RAMState w) : RAMState w :=
  L.foldl (fun s i => stepPlain i s) st

private lemma detExec_plain_one {w : ℕ} {prog : RAMProgram} {st : RAMState w} {instr : RAMInstr}
    (hh : st.halted = false) (hg : prog[st.pc]? = some instr) (hp : isPlainInstr instr = true) :
    DetExec prog 1 st (stepPlain instr st) := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by
    rw [hg] at h; cases h; simp [isPlainInstr] at hp
  have hstep : (ramStep prog st false).1 = stepPlain instr st := by
    cases instr <;> simp [isPlainInstr] at hp <;> simp [ramStep, hh, hg, stepPlain]
  rw [← hstep]; exact DetExec.single hh hng

private lemma detExec_plainSeq {w : ℕ} {prog : RAMProgram} {base : ℕ} (L : RAMProgram)
    (hAt : progAt prog base L) (hplain : ∀ i ∈ L, isPlainInstr i = true)
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog L.length st (execPlain L st) := by
  induction L generalizing base st with
  | nil => exact DetExec.refl st
  | cons a rest ih =>
    have haP : isPlainInstr a = true := hplain a (by simp)
    have hrestP : ∀ i ∈ rest, isPlainInstr i = true := fun i hi => hplain i (by simp [hi])
    have hg0 : prog[st.pc]? = some a := by
      have h0 := hAt 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at h0
      rwa [hpc]
    have h1 := detExec_plain_one hh hg0 haP
    have hpc1 : (stepPlain a st).pc = base + 1 := by
      cases a <;> simp [isPlainInstr] at haP <;> simp [stepPlain, hpc]
    have hh1 : (stepPlain a st).halted = false := by
      cases a <;> simp [isPlainInstr] at haP <;> simp [stepPlain, hh]
    have hAtRest : progAt prog (base + 1) rest := fun i hi => by
      have h := hAt (i + 1) (by simp; omega)
      simpa [add_assoc, Nat.add_comm 1 i] using h
    have hrest := ih hAtRest hrestP (stepPlain a st) hpc1 hh1
    simpa [execPlain, List.length_cons, Nat.add_comm 1 rest.length] using h1.trans hrest

private lemma detExec_branchLt_true {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ} (hh : st.halted = false)
    (hg : prog[st.pc]? = some (.branchLt a b tgt)) (hlt : (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := tgt } := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hg] at h; cases h
  have hstep : (ramStep prog st false).1 = { st with pc := tgt } := by simp [ramStep, hh, hg, hlt]
  rw [← hstep]; exact DetExec.single hh hng

private lemma detExec_branchLt_false {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ} (hh : st.halted = false)
    (hg : prog[st.pc]? = some (.branchLt a b tgt)) (hge : ¬ (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := st.pc + 1 } := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hg] at h; cases h
  have hstep : (ramStep prog st false).1 = { st with pc := st.pc + 1 } := by simp [ramStep, hh, hg, hge]
  rw [← hstep]; exact DetExec.single hh hng

private def loadVar (d : Fin 8) (k : ℕ) : RAMProgram :=
  [.loadImm 6 k, .add 6 7 6, .loadMem d 6]

private def storeVar (k : ℕ) (s : Fin 8) : RAMProgram :=
  [.loadImm 6 k, .add 6 7 6, .storeMem 6 s]

private def loadTape (d : Fin 8) (k : ℕ) : RAMProgram :=
  [.loadMem 6 7, .loadImm d k, .add 6 6 d, .loadMem d 6]

private def jmp (target : ℕ) : RAMProgram :=
  [.loadImm 5 0, .loadImm 6 1, .branchLt 5 6 target]

private lemma detExec_loadVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {dst : Fin 8}
    (_hd6 : dst ≠ 6) (_hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadVar dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
  have hd := detExec_plainSeq (loadVar dst idx) hAt
    (by intro i hi; simp [loadVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (loadVar dst idx) st =
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
    simp only [execPlain, loadVar, List.foldl_cons, List.foldl_nil, stepPlain, hpc,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6), hr7,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum, Function.update_idem]
  rwa [heq] at hd

private lemma detExec_storeVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {src : Fin 8}
    (hs6 : src ≠ 6)
    (hAt : progAt prog base (storeVar idx src))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update st.regs 6 (BitVec.ofNat w (SBase + idx))
        mem := Function.update st.mem (SBase + idx) (st.regs src) } := by
  have hd := detExec_plainSeq (storeVar idx src) hAt
    (by intro i hi; simp [storeVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (storeVar idx src) st =
      { st with
        pc := base + 3
        regs := Function.update st.regs 6 (BitVec.ofNat w (SBase + idx))
        mem := Function.update st.mem (SBase + idx) (st.regs src) } := by
    simp only [execPlain, storeVar, List.foldl_cons, List.foldl_nil, stepPlain, hpc,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6), hr7,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum, Function.update_idem, Function.update_of_ne hs6]
  rwa [heq] at hd

private lemma detExec_loadTape {w : ℕ} {prog : RAMProgram} {base idx SBase memBound : ℕ} {dst : Fin 8}
    (hd6 : dst ≠ 6) (_hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadTape dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hSBase : SBase < 2 ^ w)
    (hm0 : st.mem SBase = BitVec.ofNat w memBound) (hsum : memBound + idx < 2 ^ w) :
    DetExec prog 4 st
      { st with
        pc := base + 4
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx)))
          dst (st.mem (memBound + idx)) } := by
  have hd := detExec_plainSeq (loadTape dst idx) hAt
    (by intro i hi; simp [loadTape] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (loadTape dst idx) st =
      { st with
        pc := base + 4
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx)))
          dst (st.mem (memBound + idx)) } := by
    simp only [execPlain, loadTape, List.foldl_cons, List.foldl_nil, stepPlain, hpc, hr7,
      bv_toNat_ofNat_lt hSBase, hm0, Function.update_self, Function.update_of_ne hd6.symm,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum]
    have hreg : Function.update (Function.update (Function.update (Function.update st.regs 6 (BitVec.ofNat w memBound))
        dst (BitVec.ofNat w idx)) 6 (BitVec.ofNat w (memBound + idx))) dst (st.mem (memBound + idx)) =
        Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx))) dst (st.mem (memBound + idx)) := by
      funext r
      by_cases hrd : r = dst
      · subst hrd; simp
      · by_cases hr6 : r = 6
        · subst hr6; simp [hd6.symm]
        · simp [hrd, hr6]
    rw [hreg]
  rwa [heq] at hd

private lemma detExec_jmp {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram} {base target : ℕ}
    (hAt : progAt prog base (jmp target))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog 3 st
      { st with
        pc := target
        regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
  have h1 := detExec_plainSeq [.loadImm 5 0, .loadImm 6 1]
    (progAt_split (p₁ := [.loadImm 5 0, .loadImm 6 1]) (p₂ := [.branchLt 5 6 target]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) st hpc hh
  let st1 := execPlain [.loadImm 5 0, .loadImm 6 1] st
  have h0 : (st1.regs 5).toNat = 0 := by simp [st1, execPlain, stepPlain]
  have h1n : (st1.regs 6).toNat = 1 := by
    simp only [st1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, Function.update_self]
    exact bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg2 : prog[st1.pc]? = some (.branchLt 5 6 target) := by
    have hpc1 : st1.pc = base + 2 := by simp [st1, execPlain, stepPlain, hpc]
    rw [hpc1]; exact progAt_getElem? hAt (by simp [jmp]) (.branchLt 5 6 target) rfl
  have h2 := detExec_branchLt_true (st := st1) (by simp [st1, execPlain, stepPlain, hh]) hg2 (by omega)
  have hres := h1.trans h2
  have hst1eq : { st1 with pc := target } =
      { st with pc := target, regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
    cases st; simp [st1, execPlain, stepPlain]
  rwa [hst1eq] at hres

private lemma detExec_loadImm {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d : Fin 8} {c : ℕ}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.loadImm d c)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w c) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_add {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.add d a b)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_sub {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a b : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.sub d a b)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) } :=
  detExec_plain_one hh hg rfl

private lemma detExec_loadMem {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d a : Fin 8}
    (hh : st.halted = false) (hg : prog[st.pc]? = some (.loadMem d a)) :
    DetExec prog 1 st { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) } :=
  detExec_plain_one hh hg rfl

private def mkPkt (w : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (w8 : BitVec w) : Fin 10 → BitVec w :=
  fun f => match f.1 with
  | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
  | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
  | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0

private def isCellTemp (SBase a : ℕ) : Prop :=
  a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)

private def emitListMem {w : ℕ} (bitPos : ℕ) (L : List (Fin 10 → BitVec w))
    (m : ℕ → BitVec w) : ℕ → BitVec w := fun a =>
  if _h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
    let d := a - bitPos
    let k := d / (10 * w)
    let rem := d % (10 * w)
    if _h9 : rem < 9 * w then
      if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
      then BitVec.ofNat w 1 else 0
    else m a
  else m a

private lemma emitListMem_nil {w : ℕ} (bitPos : ℕ) (m : ℕ → BitVec w) :
    emitListMem bitPos [] m = m := by
  funext a; unfold emitListMem; simp

private lemma emitListMem_outside {w : ℕ} {bitPos a : ℕ} {L : List (Fin 10 → BitVec w)} {m : ℕ → BitVec w}
    (h : ¬ (bitPos ≤ a ∧ a < bitPos + L.length * (10 * w))) :
    emitListMem bitPos L m a = m a := by
  unfold emitListMem; rw [dif_neg h]

private lemma emitListMem_singleton {w : ℕ} (_hw : 1 ≤ w) (bitPos : ℕ)
    (pkt : Fin 10 → BitVec w) (m : ℕ → BitVec w) :
    emitListMem bitPos [pkt] m = fun a =>
      if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
        let d := a - bitPos
        if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
        then BitVec.ofNat w 1 else 0
      else m a := by
  funext a; unfold emitListMem
  simp only [List.length_singleton, one_mul]
  by_cases h10 : bitPos ≤ a ∧ a < bitPos + 10 * w
  · rw [dif_pos h10]
    have hd : a - bitPos < 10 * w := by omega
    have hdiv : (a - bitPos) / (10 * w) = 0 := Nat.div_eq_of_lt hd
    have hmod : (a - bitPos) % (10 * w) = a - bitPos := Nat.mod_eq_of_lt hd
    by_cases h9 : bitPos ≤ a ∧ a < bitPos + 9 * w
    · rw [dif_pos h9, dif_pos (by omega : (a - bitPos) % (10 * w) < 9 * w)]; simp [hdiv, hmod]
    · rw [dif_neg h9, dif_neg (by omega : ¬ (a - bitPos) % (10 * w) < 9 * w)]
  · rw [dif_neg h10, dif_neg (by omega)]

private lemma emitListMem_append {w : ℕ} (hw : 1 ≤ w) (bitPos : ℕ)
    (L₁ L₂ : List (Fin 10 → BitVec w)) (m : ℕ → BitVec w) :
    emitListMem (bitPos + L₁.length * (10 * w)) L₂ (emitListMem bitPos L₁ m) =
      emitListMem bitPos (L₁ ++ L₂) m := by
  funext a
  have hlen : (L₁ ++ L₂).length * (10 * w) = L₁.length * (10 * w) + L₂.length * (10 * w) := by
    rw [List.length_append, add_mul]
  by_cases h2 : bitPos + L₁.length * (10 * w) ≤ a ∧ a < bitPos + L₁.length * (10 * w) + L₂.length * (10 * w)
  · have h12 : bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w) := by rw [hlen]; omega
    have hnot1 : ¬ (bitPos ≤ a ∧ a < bitPos + L₁.length * (10 * w)) := by omega
    have hsub : a - bitPos = (10 * w) * L₁.length + (a - (bitPos + L₁.length * (10 * w))) := by
      have : (10 * w) * L₁.length = L₁.length * (10 * w) := mul_comm _ _
      omega
    have hpos : 0 < 10 * w := by omega
    have hdiv : (a - bitPos) / (10 * w) = L₁.length + (a - (bitPos + L₁.length * (10 * w))) / (10 * w) := by
      rw [hsub, Nat.mul_add_div hpos]
    have hmod : (a - bitPos) % (10 * w) = (a - (bitPos + L₁.length * (10 * w))) % (10 * w) := by
      rw [hsub, Nat.mul_add_mod]
    have hgetD : (L₁ ++ L₂).getD ((a - bitPos) / (10 * w)) (fun _ => 0) =
        L₂.getD ((a - (bitPos + L₁.length * (10 * w))) / (10 * w)) (fun _ => 0) := by
      rw [hdiv]
      set q2 := (a - (bitPos + L₁.length * (10 * w))) / (10 * w)
      by_cases hlt : q2 < L₂.length
      · have hlt12 : L₁.length + q2 < (L₁ ++ L₂).length := by rw [List.length_append]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt12,
          List.getElem?_eq_getElem hlt, List.getElem_append_right (Nat.le_add_right _ _)]
      · have hge12 : (L₁ ++ L₂).length ≤ L₁.length + q2 := by rw [List.length_append]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge12, List.getElem?_eq_none (by omega : L₂.length ≤ q2)]
    unfold emitListMem; rw [dif_pos h2, dif_pos h12]
    by_cases h9 : (a - (bitPos + L₁.length * (10 * w))) % (10 * w) < 9 * w
    · rw [dif_pos h9, dif_pos (by rw [hmod]; exact h9)]; simp only [hgetD, hmod]
    · have h9' : ¬ (a - bitPos) % (10 * w) < 9 * w := by rw [hmod]; exact h9
      simp only [dif_neg h9, dif_neg h9', dif_neg hnot1]
  · by_cases h1 : bitPos ≤ a ∧ a < bitPos + L₁.length * (10 * w)
    · have h12 : bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w) := by rw [hlen]; omega
      have hk : (a - bitPos) / (10 * w) < L₁.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hgetD : (L₁ ++ L₂).getD ((a - bitPos) / (10 * w)) (fun _ => 0) =
          L₁.getD ((a - bitPos) / (10 * w)) (fun _ => 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega : (a - bitPos) / (10 * w) < (L₁ ++ L₂).length),
          List.getElem?_eq_getElem hk, List.getElem_append_left hk]
      unfold emitListMem; rw [dif_neg h2, dif_pos h1, dif_pos h12]
      by_cases h9 : (a - bitPos) % (10 * w) < 9 * w
      · rw [dif_pos h9, dif_pos h9, hgetD]
      · rw [dif_neg h9, dif_neg h9]
    · have hnot12 : ¬ (bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w)) := by rw [hlen]; omega
      unfold emitListMem; rw [dif_neg h2, dif_neg h1, dif_neg hnot12]

private lemma emitListMem_congr {w : ℕ} {bitPos a : ℕ} {L : List (Fin 10 → BitVec w)} {m₁ m₂ : ℕ → BitVec w}
    (hm : m₁ a = m₂ a) : emitListMem bitPos L m₁ a = emitListMem bitPos L m₂ a := by
  unfold emitListMem; split_ifs <;> simp [hm]

private lemma emitPkt_step {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ}
    (hAt : progAt prog pc₀ (emitPktProg pc₀))
    (hDisj : memBound + 19 ≤ SBase) (hBP : SBase + 32 ≤ bitPos)
    (hBPLt : bitPos + 10 * w < 2 ^ w) (hCurLt : curPkts + 1 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmBP : st.mem (SBase + 12) = BitVec.ofNat w bitPos)
    (hmCur : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (pkt : Fin 10 → BitVec w) (hmPkt : ∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) :
    ∃ steps regs' m', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + 1) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + 10 * w) ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → m' a = emitListMem bitPos [pkt] st.mem a) ∧
      DetExec prog steps st { st with pc := pc₀ + 43, regs := regs', mem := m' } := by
  obtain ⟨steps, regs', hst, hr7', d⟩ :=
    hEPSpec hAt hDisj hBP hBPLt hCurLt st hpc hh hr7 hmB hmW hmWm1 hmBP hmCur pkt hmPkt
  refine ⟨steps, regs', _, hst, hr7', by simp, by simp, ?_, d⟩
  intro a h10 h12
  rw [emitListMem_singleton (by omega) bitPos pkt st.mem]
  simp [h10, h12]

private def outerNumWords (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) (b : Fin nO) : ℕ :=
  (outerW b + w - 1) / w

private def outerWordOff (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin nO, if i.1 < k then outerNumWords w outerW i else 0

private def sliceWord {w aw : ℕ} (v : Fin aw → Bool) (s : ℕ) : BitVec w :=
  let subLen := min w (aw - s * w)
  BitVec.ofNat w (∑ off : Fin subLen,
    if hoff : s * w + off.1 < aw then if v ⟨s * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0)

private lemma outerWordOff_add_le (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) (b : Fin nO) :
    outerWordOff w outerW b.1 + outerNumWords w outerW b ≤ outerWordOff w outerW nO := by
  unfold outerWordOff
  have h1 : (∑ i : Fin nO, if i.1 < b.1 then outerNumWords w outerW i else 0) + outerNumWords w outerW b =
      ∑ i : Fin nO, if i.1 ≤ b.1 then outerNumWords w outerW i else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hunion : Finset.univ.filter (fun i : Fin nO => i.1 ≤ b.1) =
        insert b (Finset.univ.filter (fun i : Fin nO => i.1 < b.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hunion, Finset.sum_insert (by simp)]
    omega
  rw [h1]
  exact Finset.sum_le_sum fun i _ => by
    have hi : i.1 < nO := i.2
    split_ifs <;> omega

private lemma ceilDiv_eq_zero_iff {rem w : ℕ} (hw : 1 ≤ w) :
    (rem + w - 1) / w = 0 ↔ rem = 0 := by
  constructor
  · intro h
    by_contra hne
    have hge : w ≤ rem + w - 1 := by omega
    have hpos : 1 ≤ (rem + w - 1) / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
    omega
  · intro h; subst h; exact Nat.div_eq_of_lt (by omega)

private lemma ceilDiv_sub_min {rem w : ℕ} (hw : 1 ≤ w) (hpos : 0 < rem) :
    (rem - min w rem + w - 1) / w + 1 = (rem + w - 1) / w := by
  by_cases hlt : rem < w
  · rw [min_eq_right (le_of_lt hlt), Nat.sub_self, zero_add]
    have h1 : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (rem + w - 1) / w = 1 := by
      have hge : 1 ≤ (rem + w - 1) / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
      have hlt2 : (rem + w - 1) / w < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    omega
  · rw [min_eq_left (by omega : w ≤ rem)]
    have hadd : rem - w + w - 1 + w = rem + w - 1 := by omega
    rw [← Nat.add_div_right _ hw, hadd]


/-! ## Section 2: Phase 4c Attachment-Emitter Program Definitions & Lengths -/

private def phase4EmitAttInit : RAMProgram :=
  loadVar 0 14 ++
  (.loadImm 5 3 :: .add 0 0 5 :: .loadMem 1 0 ::
  (storeVar 17 1 ++
  (.loadImm 0 0 ::
  storeVar 16 0)))

private def phase4EmitAttHead (pcTLoop pcT5 pcDone : ℕ) : RAMProgram :=
  loadVar 0 16 ++
  (loadVar 1 17 ++
  (.branchLt 0 1 (pcTLoop + 10) ::
  (jmp pcDone ++
  (.loadImm 5 1 :: .add 0 0 5 ::
  (storeVar 16 0 ++
  (loadVar 2 20 ++
  (.loadMem 0 2 ::
  (storeVar 25 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 26 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 27 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 28 0 ++
  (.add 2 2 5 :: .loadMem 0 2 ::
  (storeVar 29 0 ++
  (.add 2 2 5 :: .loadMem 3 2 :: .add 2 2 5 :: .loadMem 4 2 :: .add 2 2 5 ::
  (storeVar 20 2 ++
  (.loadImm 0 0 :: .branchLt 0 3 pcT5 :: .loadImm 0 4 ::
  (storeVar 23 0 ++
  (storeVar 30 4 ++
  (loadVar 1 21 ++
  (.add 1 1 4 :: .loadMem 0 1 ::
  storeVar 31 0)))))))))))))))))))))))

private def phase4EmitT5A (pcTLoop pcT5 : ℕ) : RAMProgram :=
  .loadImm 0 5 ::
  (storeVar 23 0 ++
  (loadVar 1 3 ++
  (.add 1 1 4 :: .loadMem 0 1 ::
  (storeVar 18 0 ++
  (.loadImm 2 32 :: .add 2 7 2 :: .add 2 2 4 :: .loadMem 1 2 ::
  (loadVar 2 5 ++
  (.add 2 2 1 ::
  (storeVar 22 2 ++
  (loadVar 0 18 ++
  (.loadImm 1 0 :: .branchLt 1 0 (pcT5 + 31) ::
  (jmp pcTLoop ++
  (loadTape 2 7 ++
  (.branchLt 0 2 (pcT5 + 40) :: .add 3 2 1 ::
  (jmp (pcT5 + 41) ++
  (.add 3 0 1 ::
  (storeVar 30 3 ++
  (loadVar 2 22 ++
  (.loadMem 0 2 ::
  storeVar 31 0))))))))))))))))))

private def phase4EmitT5B (pcT5 : ℕ) : RAMProgram :=
  loadVar 3 30 ++
  (loadVar 0 18 ++
  (.sub 0 0 3 ::
  (storeVar 18 0 ++
  (loadVar 0 29 ++
  (.add 0 0 3 ::
  (storeVar 29 0 ++
  (loadVar 2 22 ++
  (.loadImm 5 1 :: .add 2 2 5 ::
  (storeVar 22 2 ++
  jmp (pcT5 + 23))))))))))

private def phase4CellDone (pc4 : ℕ) : RAMProgram :=
  loadVar 0 13 ++
  (.loadImm 5 1 :: .add 0 0 5 ::
  (storeVar 13 0 ++
  jmp pc4))

private def phase4EmitAttProg (emitPktProg : ℕ → RAMProgram) (pcEAtt pc4 : ℕ) : RAMProgram :=
  let pcTLoop := pcEAtt + 13
  let pcT5 := pcTLoop + 113
  let pcDone := pcT5 + 122
  phase4EmitAttInit ++
  (phase4EmitAttHead pcTLoop pcT5 pcDone ++
  (emitPktProg (pcTLoop + 67) ++
  (jmp pcTLoop ++
  (phase4EmitT5A pcTLoop pcT5 ++
  (emitPktProg (pcT5 + 51) ++
  (phase4EmitT5B pcT5 ++
  phase4CellDone pc4))))))

private lemma phase4EmitAttInit_len : phase4EmitAttInit.length = 13 := by
  simp only [phase4EmitAttInit, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar]
private lemma phase4EmitAttHead_len (pc1 pc2 pc3 : ℕ) : (phase4EmitAttHead pc1 pc2 pc3).length = 67 := by
  simp only [phase4EmitAttHead, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]
private lemma phase4EmitT5A_len (pc1 pc2 : ℕ) : (phase4EmitT5A pc1 pc2).length = 51 := by
  simp only [phase4EmitT5A, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, loadTape, jmp]
private lemma phase4EmitT5B_len (pc : ℕ) : (phase4EmitT5B pc).length = 28 := by
  simp only [phase4EmitT5B, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]
private lemma phase4CellDone_len (pc : ℕ) : (phase4CellDone pc).length = 11 := by
  simp only [phase4CellDone, List.length_append, List.length_cons, List.length_nil, loadVar, storeVar, jmp]

private lemma phase4EmitAttProg_len (emitPktProg : ℕ → RAMProgram) (hEP : ∀ pc, (emitPktProg pc).length = 43)
    (pcEAtt pc4 : ℕ) : (phase4EmitAttProg emitPktProg pcEAtt pc4).length = 259 := by
  simp only [phase4EmitAttProg, List.length_append, phase4EmitAttInit_len, phase4EmitAttHead_len,
    phase4EmitT5A_len, phase4EmitT5B_len, phase4CellDone_len, hEP, jmp, List.length_cons, List.length_nil]


/-! ## Section 3: Modular Block Specifications -/

/-- `phase4EmitAttInit` (`13` steps): sets `limit := nT`, `idx := 0`. -/
private lemma phase4EmitAttInit_spec {w : ℕ}
    {prog : RAMProgram} {pcEAtt SBase cp nT : ℕ}
    (hAt : progAt prog pcEAtt phase4EmitAttInit)
    (hSBw : SBase + 32 < 2 ^ w) (hCp3 : cp + 3 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcEAtt) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hm14 : st.mem (SBase + 14) = BitVec.ofNat w cp)
    (hmCp3 : st.mem (cp + 3) = BitVec.ofNat w nT) :
    let m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 16 then BitVec.ofNat w 0
      else if a = SBase + 17 then BitVec.ofNat w nT
      else st.mem a
    ∃ r1, r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 13 st { st with pc := pcEAtt + 13, regs := r1, mem := m1 } := by
  dsimp only
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 16 then BitVec.ofNat w 0
    else if a = SBase + 17 then BitVec.ofNat w nT
    else st.mem a
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 14).length = 3)
  obtain ⟨h3, h⟩ := progAt_cons_peel h; obtain ⟨h4, h⟩ := progAt_cons_peel h; obtain ⟨h5, h⟩ := progAt_cons_peel h
  obtain ⟨h6, h⟩ := progAt_peel h (by rfl : (storeVar 17 1).length = 3)
  obtain ⟨h9, h10⟩ := progAt_cons_peel h
  have d0 := detExec_loadVar (by decide) (by decide) h0 st hpc hh hr7 (by omega)
  set s1 := { st with pc := pcEAtt + 3, regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 14))) 0 (st.mem (SBase + 14)) }
  have hs1r0 : s1.regs 0 = BitVec.ofNat w cp := by simp [s1, hm14]
  have d1 := detExec_loadImm (st := s1) hh h3
  set s2 := { s1 with pc := pcEAtt + 4, regs := Function.update s1.regs 5 (BitVec.ofNat w 3) }
  have d2 := detExec_add (st := s2) hh h4
  set s3 := { s2 with pc := pcEAtt + 5, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 5) }
  have hs3r0 : s3.regs 0 = BitVec.ofNat w (cp + 3) := by simp [s3, s2, hs1r0, bv_ofNat_add]
  have d3 := detExec_loadMem (st := s3) hh h5
  set s4 := { s3 with pc := pcEAtt + 6, regs := Function.update s3.regs 1 (s3.mem (s3.regs 0).toNat) }
  have hs4r1 : s4.regs 1 = BitVec.ofNat w nT := by
    dsimp only [s4]; rw [Function.update_self, hs3r0, bv_toNat_ofNat_lt hCp3]; exact hmCp3
  have d4 := detExec_storeVar (by decide) h6 s4 rfl hh (by simpa [s4, s3, s2, s1] using hr7) (by omega)
  set s5 := { s4 with pc := pcEAtt + 9, regs := Function.update s4.regs 6 (BitVec.ofNat w (SBase + 17)), mem := Function.update st.mem (SBase + 17) (s4.regs 1) }
  have d5 := detExec_loadImm (st := s5) hh h9
  set s6 := { s5 with pc := pcEAtt + 10, regs := Function.update s5.regs 0 (BitVec.ofNat w 0) }
  have d6 := detExec_storeVar (by decide) h10 s6 rfl hh (by simpa [s6, s5, s4, s3, s2, s1] using hr7) (by omega)
  have hm1Eq : Function.update s6.mem (SBase + 16) (s6.regs 0) = m1 := by
    funext a
    by_cases h16 : a = SBase + 16
    · subst h16; simp [s6, m1]
    · by_cases h17 : a = SBase + 17
      · subst h17; simp [s6, s5, hs4r1, m1]
      · simp [s6, s5, m1, h16, h17]
  refine ⟨Function.update s6.regs 6 (BitVec.ofNat w (SBase + 16)),
    by simp [s6, s5, s4, s3, s2, s1, hr7], ?_⟩
  have dall := (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6
  have hseq : { s6 with pc := pcEAtt + 13, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update s6.mem (SBase + 16) (s6.regs 0) } =
      { st with pc := pcEAtt + 13, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 16)), mem := m1 } := by
    cases st; dsimp only [s6, s5, s4, s3, s2, s1]; rw [hm1Eq]
  exact hseq ▸ dall

/-- `phase4CellDone` (`11` steps): increments `c := c + 1` and jumps to `pc4`. -/
private lemma phase4CellDone_spec {w : ℕ} (hw : 1 ≤ w)
    {prog : RAMProgram} {pcDone pc4 SBase c : ℕ}
    (hAt : progAt prog pcDone (phase4CellDone pc4))
    (hSBw : SBase + 32 < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : r 7 = BitVec.ofNat w SBase) (hm13 : m (SBase + 13) = BitVec.ofNat w c) :
    ∃ r', r' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 11 { st with pc := pcDone, regs := r, mem := m }
        { st with pc := pc4, regs := r', mem := Function.update m (SBase + 13) (BitVec.ofNat w (c + 1)) } := by
  obtain ⟨h0, h⟩ := progAt_peel hAt (by rfl : (loadVar 0 13).length = 3)
  obtain ⟨h3, h⟩ := progAt_cons_peel h; obtain ⟨h4, h⟩ := progAt_cons_peel h
  obtain ⟨h5, h8⟩ := progAt_peel h (by rfl : (storeVar 13 0).length = 3)
  have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcDone, regs := r, mem := m } rfl hh hr7 (by omega)
  set s1 := { st with pc := pcDone + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 13))) 0 (m (SBase + 13)), mem := m }
  have d1 := detExec_loadImm (st := s1) hh h3
  set s2 := { s1 with pc := pcDone + 4, regs := Function.update s1.regs 5 (BitVec.ofNat w 1) }
  have d2 := detExec_add (st := s2) hh h4
  set s3 := { s2 with pc := pcDone + 5, regs := Function.update s2.regs 0 (s2.regs 0 + s2.regs 5) }
  have hs3r0 : s3.regs 0 = BitVec.ofNat w (c + 1) := by
    have h0' : s2.regs 0 = BitVec.ofNat w c := by simp [s2, s1, hm13]
    dsimp only [s3]; rw [Function.update_self, h0']; simp [s2, bv_ofNat_add]
  have d3 := detExec_storeVar (by decide) h5 s3 rfl hh (by simpa [s3, s2, s1] using hr7) (by omega)
  set s4 := { s3 with pc := pcDone + 8, regs := Function.update s3.regs 6 (BitVec.ofNat w (SBase + 13)), mem := Function.update m (SBase + 13) (s3.regs 0) }
  have d4 := detExec_jmp hw h8 s4 rfl hh
  refine ⟨Function.update (Function.update s4.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
    by simp [s4, s3, s2, s1, hr7], ?_⟩
  have dall := (((d0.trans d1).trans d2).trans d3).trans d4
  have hseq : { s4 with pc := pc4, regs := Function.update (Function.update s4.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } =
      { st with pc := pc4, regs := Function.update (Function.update s4.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), mem := Function.update m (SBase + 13) (BitVec.ofNat w (c + 1)) } := by
    cases st; dsimp only [s4]; rw [hs3r0]
  exact hseq ▸ dall

/-- `phase4EmitAttHead` exit (`idx = nT`, `10` steps → `pcDone`). -/
private lemma phase4EmitAttHead_exit {w : ℕ} (hw : 1 ≤ w)
    {prog : RAMProgram} {pcTLoop pcT5 pcDone SBase nT : ℕ}
    (hAtH : progAt prog pcTLoop (phase4EmitAttHead pcTLoop pcT5 pcDone))
    (hSBw : SBase + 32 < 2 ^ w) (hnTLt : nT < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : r 7 = BitVec.ofNat w SBase)
    (hm16 : m (SBase + 16) = BitVec.ofNat w nT)
    (hm17 : m (SBase + 17) = BitVec.ofNat w nT) :
    ∃ r', r' 7 = BitVec.ofNat w SBase ∧
      DetExec prog 10 { st with pc := pcTLoop, regs := r, mem := m }
        { st with pc := pcDone, regs := r', mem := m } := by
  obtain ⟨h0, h⟩ := progAt_peel hAtH (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨h7, _⟩ := progAt_peel h (by rfl : (jmp pcDone).length = 3)
  have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcTLoop, regs := r, mem := m } rfl hh hr7 (by omega)
  set s1 := { st with pc := pcTLoop + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
  have d1 := detExec_loadVar (by decide) (by decide) h3 s1 rfl hh (by simpa [s1] using hr7) (by omega)
  set s2 := { s1 with pc := pcTLoop + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
  have d2 := detExec_branchLt_false (st := s2) hh h6 (by simp [s2, s1, hm16, hm17, bv_toNat_ofNat_lt hnTLt])
  have d3 := detExec_jmp hw h7 { s2 with pc := pcTLoop + 7 } rfl hh
  exact ⟨Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
    by simp [s2, s1, hr7], ((d0.trans d1).trans d2).trans d3⟩

/-- First 50 instructions of `phase4EmitAttHead` (`idx < nT`, `47` steps): loads all 7 fields of `att`,
stores `pkt[2..6] := att[0..4]`, advances `idx` and `curPtr`, leaves `r3 = att 5`, `r4 = att 6`. -/
private lemma phase4EmitAttHead_load {w : ℕ}
    {prog : RAMProgram} {pcTLoop pcT5 pcDone SBase idx nT curPtr : ℕ}
    (att_j : Fin 7 → ℕ)
    (hAtH : progAt prog pcTLoop (phase4EmitAttHead pcTLoop pcT5 pcDone))
    (hidxLt : idx < nT) (hnTLt : nT < 2 ^ w) (hSBw : SBase + 32 < 2 ^ w)
    (hCurEnd : curPtr + 7 ≤ SBase)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : r 7 = BitVec.ofNat w SBase)
    (hm16 : m (SBase + 16) = BitVec.ofNat w idx)
    (hm17 : m (SBase + 17) = BitVec.ofNat w nT)
    (hm20 : m (SBase + 20) = BitVec.ofNat w curPtr)
    (hmAtt : ∀ f : Fin 7, m (curPtr + f.1) = BitVec.ofNat w (att_j f)) :
    let mA : ℕ → BitVec w := fun a =>
      if a = SBase + 16 then BitVec.ofNat w (idx + 1)
      else if a = SBase + 20 then BitVec.ofNat w (curPtr + 7)
      else if a = SBase + 25 then BitVec.ofNat w (att_j 0)
      else if a = SBase + 26 then BitVec.ofNat w (att_j 1)
      else if a = SBase + 27 then BitVec.ofNat w (att_j 2)
      else if a = SBase + 28 then BitVec.ofNat w (att_j 3)
      else if a = SBase + 29 then BitVec.ofNat w (att_j 4)
      else m a
    ∃ rA, rA 3 = BitVec.ofNat w (att_j 5) ∧ rA 4 = BitVec.ofNat w (att_j 6) ∧
      rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 47 { st with pc := pcTLoop, regs := r, mem := m }
        { st with pc := pcTLoop + 50, regs := rA, mem := mA } := by
  dsimp only
  set mA : ℕ → BitVec w := fun a =>
    if a = SBase + 16 then BitVec.ofNat w (idx + 1)
    else if a = SBase + 20 then BitVec.ofNat w (curPtr + 7)
    else if a = SBase + 25 then BitVec.ofNat w (att_j 0)
    else if a = SBase + 26 then BitVec.ofNat w (att_j 1)
    else if a = SBase + 27 then BitVec.ofNat w (att_j 2)
    else if a = SBase + 28 then BitVec.ofNat w (att_j 3)
    else if a = SBase + 29 then BitVec.ofNat w (att_j 4)
    else m a
  obtain ⟨h0, h⟩ := progAt_peel hAtH (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pcDone).length = 3)
  obtain ⟨h10, h⟩ := progAt_cons_peel h; obtain ⟨h11, h⟩ := progAt_cons_peel h
  obtain ⟨h12, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
  obtain ⟨h15, h⟩ := progAt_peel h (by rfl : (loadVar 2 20).length = 3)
  obtain ⟨h18, h⟩ := progAt_cons_peel h
  obtain ⟨h19, h⟩ := progAt_peel h (by rfl : (storeVar 25 0).length = 3)
  obtain ⟨h22, h⟩ := progAt_cons_peel h; obtain ⟨h23, h⟩ := progAt_cons_peel h
  obtain ⟨h24, h⟩ := progAt_peel h (by rfl : (storeVar 26 0).length = 3)
  obtain ⟨h27, h⟩ := progAt_cons_peel h; obtain ⟨h28, h⟩ := progAt_cons_peel h
  obtain ⟨h29, h⟩ := progAt_peel h (by rfl : (storeVar 27 0).length = 3)
  obtain ⟨h32, h⟩ := progAt_cons_peel h; obtain ⟨h33, h⟩ := progAt_cons_peel h
  obtain ⟨h34, h⟩ := progAt_peel h (by rfl : (storeVar 28 0).length = 3)
  obtain ⟨h37, h⟩ := progAt_cons_peel h; obtain ⟨h38, h⟩ := progAt_cons_peel h
  obtain ⟨h39, h⟩ := progAt_peel h (by rfl : (storeVar 29 0).length = 3)
  obtain ⟨h42, h⟩ := progAt_cons_peel h; obtain ⟨h43, h⟩ := progAt_cons_peel h
  obtain ⟨h44, h⟩ := progAt_cons_peel h; obtain ⟨h45, h⟩ := progAt_cons_peel h
  obtain ⟨h46, h⟩ := progAt_cons_peel h
  obtain ⟨h47, _⟩ := progAt_peel h (by rfl : (storeVar 20 2).length = 3)
  -- Sub-chunk 1 (`15` steps): `pcTLoop → pcTLoop + 18`
  set m1 := Function.update m (SBase + 16) (BitVec.ofNat w (idx + 1))
  have hC1 : ∃ r1, r1 2 = BitVec.ofNat w curPtr ∧ r1 5 = BitVec.ofNat w 1 ∧ r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 15 { st with pc := pcTLoop, regs := r, mem := m } { st with pc := pcTLoop + 18, regs := r1, mem := m1 } := by
    have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcTLoop, regs := r, mem := m } rfl hh hr7 (by omega)
    set s1 := { st with pc := pcTLoop + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 16))) 0 (m (SBase + 16)), mem := m }
    have d1 := detExec_loadVar (by decide) (by decide) h3 s1 rfl hh (by simpa [s1] using hr7) (by omega)
    set s2 := { s1 with pc := pcTLoop + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 17))) 1 (s1.mem (SBase + 17)) }
    have d2 : DetExec prog 1 s2 { s2 with pc := pcTLoop + 10 } :=
      detExec_branchLt_true hh h6 (by simp [s2, s1, hm16, hm17, bv_toNat_ofNat_lt (by omega : idx < 2 ^ w), bv_toNat_ofNat_lt hnTLt, hidxLt])
    have d3 := detExec_loadImm (st := { s2 with pc := pcTLoop + 10 }) hh h10
    set s4 := { s2 with pc := pcTLoop + 11, regs := Function.update s2.regs 5 (BitVec.ofNat w 1) }
    have d4 := detExec_add (st := s4) hh h11
    set s5 := { s4 with pc := pcTLoop + 12, regs := Function.update s4.regs 0 (s4.regs 0 + s4.regs 5) }
    have hs5r0 : s5.regs 0 = BitVec.ofNat w (idx + 1) := by
      have h0' : s4.regs 0 = BitVec.ofNat w idx := by simp [s4, s2, s1, hm16]
      dsimp only [s5]; rw [Function.update_self, h0']; simp [s4, bv_ofNat_add]
    have d5 := detExec_storeVar (by decide) h12 s5 rfl hh (by simpa [s5, s4, s2, s1] using hr7) (by omega)
    set s6 := { s5 with pc := pcTLoop + 15, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 16)), mem := Function.update m (SBase + 16) (s5.regs 0) }
    have d6 := detExec_loadVar (by decide) (by decide) h15 s6 rfl hh (by simpa [s6, s5, s4, s2, s1] using hr7) (by omega)
    refine ⟨Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s6.mem (SBase + 20)),
      by simp [s6, hm20], by simp [s6, s5, s4], by simp [s6, s5, s4, s2, s1, hr7], ?_⟩
    have dall := (((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6
    have hseq : { s6 with pc := pcTLoop + 18, regs := Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s6.mem (SBase + 20)) } =
        { st with pc := pcTLoop + 18, regs := Function.update (Function.update s6.regs 6 (BitVec.ofNat w (SBase + 20))) 2 (s6.mem (SBase + 20)), mem := m1 } := by
      cases st; dsimp only [s6]; rw [hs5r0]
    exact hseq ▸ dall
  obtain ⟨r1, hr1_2, hr1_5, hr1_7, dC1⟩ := hC1
  -- Sub-chunk 2 (`14` steps): `pcTLoop + 18 → pcTLoop + 32`, loads `att 0, 1, 2` into `25, 26, 27`
  set m2 := fun a =>
    if a = SBase + 25 then BitVec.ofNat w (att_j 0)
    else if a = SBase + 26 then BitVec.ofNat w (att_j 1)
    else if a = SBase + 27 then BitVec.ofNat w (att_j 2)
    else m1 a
  have hC2 : ∃ r2, r2 2 = BitVec.ofNat w (curPtr + 2) ∧ r2 5 = BitVec.ofNat w 1 ∧ r2 7 = BitVec.ofNat w SBase ∧
      DetExec prog 14 { st with pc := pcTLoop + 18, regs := r1, mem := m1 } { st with pc := pcTLoop + 32, regs := r2, mem := m2 } := by
    have d0 := detExec_loadMem (st := { st with pc := pcTLoop + 18, regs := r1, mem := m1 }) hh h18
    set u1 := { st with pc := pcTLoop + 19, regs := Function.update r1 0 (m1 (r1 2).toNat), mem := m1 }
    have hu1r0 : u1.regs 0 = BitVec.ofNat w (att_j 0) := by
      dsimp only [u1]; rw [Function.update_self, hr1_2, bv_toNat_ofNat_lt (by omega : curPtr < 2 ^ w)]
      have := hmAtt 0; simp [m1, show curPtr ≠ SBase + 16 by omega]; simpa using this
    have d1 := detExec_storeVar (by decide) h19 u1 rfl hh (by simpa [u1] using hr1_7) (by omega)
    set u2 := { u1 with pc := pcTLoop + 22, regs := Function.update u1.regs 6 (BitVec.ofNat w (SBase + 25)), mem := Function.update m1 (SBase + 25) (u1.regs 0) }
    have d2 := detExec_add (st := u2) hh h22
    set u3 := { u2 with pc := pcTLoop + 23, regs := Function.update u2.regs 2 (u2.regs 2 + u2.regs 5) }
    have hu3r2 : u3.regs 2 = BitVec.ofNat w (curPtr + 1) := by
      have h2' : u2.regs 2 = BitVec.ofNat w curPtr := by simp [u2, u1, hr1_2]
      have h5' : u2.regs 5 = BitVec.ofNat w 1 := by simp [u2, u1, hr1_5]
      dsimp only [u3]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d3 := detExec_loadMem (st := u3) hh h23
    set u4 := { u3 with pc := pcTLoop + 24, regs := Function.update u3.regs 0 (u3.mem (u3.regs 2).toNat) }
    have hu4r0 : u4.regs 0 = BitVec.ofNat w (att_j 1) := by
      dsimp only [u4]; rw [Function.update_self, hu3r2, bv_toNat_ofNat_lt (by omega : curPtr + 1 < 2 ^ w)]
      change u2.mem (curPtr + 1) = _
      dsimp only [u2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hmAtt 1
    have d4 := detExec_storeVar (by decide) h24 u4 rfl hh (by simpa [u4, u3, u2, u1] using hr1_7) (by omega)
    set u5 := { u4 with pc := pcTLoop + 27, regs := Function.update u4.regs 6 (BitVec.ofNat w (SBase + 26)), mem := Function.update u4.mem (SBase + 26) (u4.regs 0) }
    have d5 := detExec_add (st := u5) hh h27
    set u6 := { u5 with pc := pcTLoop + 28, regs := Function.update u5.regs 2 (u5.regs 2 + u5.regs 5) }
    have hu6r2 : u6.regs 2 = BitVec.ofNat w (curPtr + 2) := by
      have h2' : u5.regs 2 = BitVec.ofNat w (curPtr + 1) := by simp [u5, u4, hu3r2]
      have h5' : u5.regs 5 = BitVec.ofNat w 1 := by simp [u5, u4, u3, u2, u1, hr1_5]
      dsimp only [u6]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d6 := detExec_loadMem (st := u6) hh h28
    set u7 := { u6 with pc := pcTLoop + 29, regs := Function.update u6.regs 0 (u6.mem (u6.regs 2).toNat) }
    have hu7r0 : u7.regs 0 = BitVec.ofNat w (att_j 2) := by
      dsimp only [u7]; rw [Function.update_self, hu6r2, bv_toNat_ofNat_lt (by omega : curPtr + 2 < 2 ^ w)]
      change u5.mem (curPtr + 2) = _
      dsimp only [u5, u4, u3, u2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hmAtt 2
    have d7 := detExec_storeVar (by decide) h29 u7 rfl hh (by simpa [u7, u6, u5, u4, u3, u2, u1] using hr1_7) (by omega)
    have hm2Eq : Function.update u7.mem (SBase + 27) (u7.regs 0) = m2 := by
      funext a
      by_cases h27' : a = SBase + 27; · subst h27'; simp [hu7r0, m2]
      by_cases h26' : a = SBase + 26; · subst h26'; simp [u7, u6, u5, hu4r0, m2]
      by_cases h25' : a = SBase + 25; · subst h25'; simp [u7, u6, u5, u4, u3, u2, hu1r0, m2]
      simp [u7, u6, u5, u4, u3, u2, m2, h27', h26', h25']
    refine ⟨Function.update u7.regs 6 (BitVec.ofNat w (SBase + 27)),
      by simp [u7, hu6r2], by simp [u7, u6, u5, u4, u3, u2, u1, hr1_5],
      by simp [u7, u6, u5, u4, u3, u2, u1, hr1_7], ?_⟩
    have dall := ((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7
    have hseq : { u7 with pc := pcTLoop + 32, regs := Function.update u7.regs 6 (BitVec.ofNat w (SBase + 27)), mem := Function.update u7.mem (SBase + 27) (u7.regs 0) } =
        { st with pc := pcTLoop + 32, regs := Function.update u7.regs 6 (BitVec.ofNat w (SBase + 27)), mem := m2 } := by
      cases st; dsimp only [u7, u6, u5, u4, u3, u2, u1]; rw [hm2Eq]
    exact hseq ▸ dall
  obtain ⟨r2, hr2_2, hr2_5, hr2_7, dC2⟩ := hC2
  -- Sub-chunk 3 (`18` steps): `pcTLoop + 32 → pcTLoop + 50`, loads `att 3, 4, 5, 6`, stores `28, 29, 20`
  have hm2_lt : ∀ a, a < SBase → m2 a = m a := fun a ha => by
    simp [m2, m1, show a ≠ SBase + 25 by omega, show a ≠ SBase + 26 by omega,
      show a ≠ SBase + 27 by omega, show a ≠ SBase + 16 by omega]
  have hC3 : ∃ rA, rA 3 = BitVec.ofNat w (att_j 5) ∧ rA 4 = BitVec.ofNat w (att_j 6) ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 18 { st with pc := pcTLoop + 32, regs := r2, mem := m2 } { st with pc := pcTLoop + 50, regs := rA, mem := mA } := by
    have d0 := detExec_add (st := { st with pc := pcTLoop + 32, regs := r2, mem := m2 }) hh h32
    set v1 := { st with pc := pcTLoop + 33, regs := Function.update r2 2 (r2 2 + r2 5), mem := m2 }
    have hv1r2 : v1.regs 2 = BitVec.ofNat w (curPtr + 3) := by simp [v1, hr2_2, hr2_5, bv_ofNat_add]
    have d1 := detExec_loadMem (st := v1) hh h33
    set v2 := { v1 with pc := pcTLoop + 34, regs := Function.update v1.regs 0 (m2 (v1.regs 2).toNat) }
    have hv2r0 : v2.regs 0 = BitVec.ofNat w (att_j 3) := by
      dsimp only [v2]; rw [Function.update_self, hv1r2, bv_toNat_ofNat_lt (by omega : curPtr + 3 < 2 ^ w), hm2_lt _ (by omega)]
      simpa using hmAtt 3
    have d2 := detExec_storeVar (by decide) h34 v2 rfl hh (by simpa [v2, v1] using hr2_7) (by omega)
    set v3 := { v2 with pc := pcTLoop + 37, regs := Function.update v2.regs 6 (BitVec.ofNat w (SBase + 28)), mem := Function.update m2 (SBase + 28) (v2.regs 0) }
    have d3 := detExec_add (st := v3) hh h37
    set v4 := { v3 with pc := pcTLoop + 38, regs := Function.update v3.regs 2 (v3.regs 2 + v3.regs 5) }
    have hv4r2 : v4.regs 2 = BitVec.ofNat w (curPtr + 4) := by
      have h2' : v3.regs 2 = BitVec.ofNat w (curPtr + 3) := by simp [v3, v2, hv1r2]
      have h5' : v3.regs 5 = BitVec.ofNat w 1 := by simp [v3, v2, v1, hr2_5]
      dsimp only [v4]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d4 := detExec_loadMem (st := v4) hh h38
    set v5 := { v4 with pc := pcTLoop + 39, regs := Function.update v4.regs 0 (v4.mem (v4.regs 2).toNat) }
    have hv5r0 : v5.regs 0 = BitVec.ofNat w (att_j 4) := by
      dsimp only [v5]; rw [Function.update_self, hv4r2, bv_toNat_ofNat_lt (by omega : curPtr + 4 < 2 ^ w)]
      change v3.mem (curPtr + 4) = _
      dsimp only [v3]
      rw [Function.update_of_ne (by omega), hm2_lt (curPtr + 4) (by omega)]
      exact hmAtt 4
    have d5 := detExec_storeVar (by decide) h39 v5 rfl hh (by simpa [v5, v4, v3, v2, v1] using hr2_7) (by omega)
    set v6 := { v5 with pc := pcTLoop + 42, regs := Function.update v5.regs 6 (BitVec.ofNat w (SBase + 29)), mem := Function.update v5.mem (SBase + 29) (v5.regs 0) }
    have d6 := detExec_add (st := v6) hh h42
    set v7 := { v6 with pc := pcTLoop + 43, regs := Function.update v6.regs 2 (v6.regs 2 + v6.regs 5) }
    have hv7r2 : v7.regs 2 = BitVec.ofNat w (curPtr + 5) := by
      have h2' : v6.regs 2 = BitVec.ofNat w (curPtr + 4) := by simp [v6, v5, hv4r2]
      have h5' : v6.regs 5 = BitVec.ofNat w 1 := by simp [v6, v5, v4, v3, v2, v1, hr2_5]
      dsimp only [v7]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d7 := detExec_loadMem (st := v7) hh h43
    set v8 := { v7 with pc := pcTLoop + 44, regs := Function.update v7.regs 3 (v7.mem (v7.regs 2).toNat) }
    have hv8r3 : v8.regs 3 = BitVec.ofNat w (att_j 5) := by
      dsimp only [v8]; rw [Function.update_self, hv7r2, bv_toNat_ofNat_lt (by omega : curPtr + 5 < 2 ^ w)]
      change v6.mem (curPtr + 5) = _
      dsimp only [v6, v5, v4, v3]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_lt (curPtr + 5) (by omega)]
      exact hmAtt 5
    have d8 := detExec_add (st := v8) hh h44
    set v9 := { v8 with pc := pcTLoop + 45, regs := Function.update v8.regs 2 (v8.regs 2 + v8.regs 5) }
    have hv9r2 : v9.regs 2 = BitVec.ofNat w (curPtr + 6) := by
      have h2' : v8.regs 2 = BitVec.ofNat w (curPtr + 5) := by simp [v8, hv7r2]
      have h5' : v8.regs 5 = BitVec.ofNat w 1 := by simp [v8, v7, v6, v5, v4, v3, v2, v1, hr2_5]
      dsimp only [v9]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d9 := detExec_loadMem (st := v9) hh h45
    set v10 := { v9 with pc := pcTLoop + 46, regs := Function.update v9.regs 4 (v9.mem (v9.regs 2).toNat) }
    have hv10r4 : v10.regs 4 = BitVec.ofNat w (att_j 6) := by
      dsimp only [v10]; rw [Function.update_self, hv9r2, bv_toNat_ofNat_lt (by omega : curPtr + 6 < 2 ^ w)]
      change v6.mem (curPtr + 6) = _
      dsimp only [v6, v5, v4, v3]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_lt (curPtr + 6) (by omega)]
      exact hmAtt 6
    have d10 := detExec_add (st := v10) hh h46
    set v11 := { v10 with pc := pcTLoop + 47, regs := Function.update v10.regs 2 (v10.regs 2 + v10.regs 5) }
    have hv11r2 : v11.regs 2 = BitVec.ofNat w (curPtr + 7) := by
      have h2' : v10.regs 2 = BitVec.ofNat w (curPtr + 6) := by simp [v10, hv9r2]
      have h5' : v10.regs 5 = BitVec.ofNat w 1 := by simp [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, hr2_5]
      dsimp only [v11]; rw [Function.update_self, h2', h5', bv_ofNat_add]
    have d11 := detExec_storeVar (by decide) h47 v11 rfl hh (by simpa [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1] using hr2_7) (by omega)
    have hmAEq : Function.update v11.mem (SBase + 20) (v11.regs 2) = mA := by
      funext a
      by_cases h20' : a = SBase + 20; · subst h20'; simp [hv11r2, mA]
      by_cases h29' : a = SBase + 29; · subst h29'; simp [v11, v10, v9, v8, v7, v6, hv5r0, mA]
      by_cases h28' : a = SBase + 28; · subst h28'; simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, hv2r0, mA]
      by_cases h27' : a = SBase + 27; · subst h27'; simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, m2, mA]
      by_cases h26' : a = SBase + 26; · subst h26'; simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, m2, mA]
      by_cases h25' : a = SBase + 25; · subst h25'; simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, m2, mA]
      by_cases h16' : a = SBase + 16; · subst h16'; simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, m2, m1, mA]
      simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, m2, m1, mA, h20', h29', h28', h27', h26', h25', h16']
    refine ⟨Function.update v11.regs 6 (BitVec.ofNat w (SBase + 20)),
      by simp [v11, v10, v9, hv8r3], by simp [v11, hv10r4],
      by simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, hr2_7], ?_⟩
    have dall := ((((((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8).trans d9).trans d10).trans d11
    have hseq : { v11 with pc := pcTLoop + 50, regs := Function.update v11.regs 6 (BitVec.ofNat w (SBase + 20)), mem := Function.update v11.mem (SBase + 20) (v11.regs 2) } =
        { st with pc := pcTLoop + 50, regs := Function.update v11.regs 6 (BitVec.ofNat w (SBase + 20)), mem := mA } := by
      cases st; dsimp only [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1]; rw [hmAEq]
    exact hseq ▸ dall
  obtain ⟨rA, hrA3, hrA4, hrA7, dC3⟩ := hC3
  exact ⟨rA, hrA3, hrA4, hrA7, (dC1.trans dC2).trans dC3⟩

/-- Tail of `phase4EmitAttHead` (`pcTLoop + 50`, `17` steps if `att 5 = 0` → `pcTLoop + 67`;
`2` steps if `att 5 = 1` → `pcT5`). -/
private lemma phase4EmitAttHead_branch {w : ℕ} (hw : 1 ≤ w)
    {prog : RAMProgram} {pcTLoop pcT5 pcDone SBase intWBase nI b a5 : ℕ}
    (intW : Fin nI → ℕ)
    (hAtH : progAt prog pcTLoop (phase4EmitAttHead pcTLoop pcT5 pcDone))
    (hSBw : SBase + 32 < 2 ^ w) (hIntEnd : intWBase + nI ≤ SBase)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr3 : r 3 = BitVec.ofNat w a5) (hr4 : r 4 = BitVec.ofNat w b) (hr7 : r 7 = BitVec.ofNat w SBase)
    (hm21 : m (SBase + 21) = BitVec.ofNat w intWBase)
    (hmInt : ∀ k : Fin nI, m (intWBase + k.1) = BitVec.ofNat w (intW k)) :
    (a5 = 0 → ∀ hb : b < nI,
      let m4 : ℕ → BitVec w := fun a =>
        if a = SBase + 23 then BitVec.ofNat w 4
        else if a = SBase + 30 then BitVec.ofNat w b
        else if a = SBase + 31 then BitVec.ofNat w (intW ⟨b, hb⟩)
        else m a
      ∃ r', r' 7 = BitVec.ofNat w SBase ∧
        DetExec prog 17 { st with pc := pcTLoop + 50, regs := r, mem := m }
          { st with pc := pcTLoop + 67, regs := r', mem := m4 }) ∧
    (a5 = 1 →
      ∃ r', r' 4 = BitVec.ofNat w b ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec prog 2 { st with pc := pcTLoop + 50, regs := r, mem := m }
          { st with pc := pcT5, regs := r', mem := m }) := by
  obtain ⟨_, h⟩ := progAt_peel hAtH (by rfl : (loadVar 0 16).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 1 17).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (jmp pcDone).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 16 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 2 20).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 25 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 26 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 27 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 28 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 29 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 20 2).length = 3)
  obtain ⟨h50, h⟩ := progAt_cons_peel h; obtain ⟨h51, h⟩ := progAt_cons_peel h; obtain ⟨h52, h⟩ := progAt_cons_peel h
  obtain ⟨h53, h⟩ := progAt_peel h (by rfl : (storeVar 23 0).length = 3)
  obtain ⟨h56, h⟩ := progAt_peel h (by rfl : (storeVar 30 4).length = 3)
  obtain ⟨h59, h⟩ := progAt_peel h (by rfl : (loadVar 1 21).length = 3)
  obtain ⟨h62, h⟩ := progAt_cons_peel h; obtain ⟨h63, h64⟩ := progAt_cons_peel h
  have d0 := detExec_loadImm (st := { st with pc := pcTLoop + 50, regs := r, mem := m }) hh h50
  set s1 := { st with pc := pcTLoop + 51, regs := Function.update r 0 (BitVec.ofNat w 0), mem := m }
  constructor
  · intro ha5 hb
    dsimp only
    set m4 : ℕ → BitVec w := fun a =>
      if a = SBase + 23 then BitVec.ofNat w 4
      else if a = SBase + 30 then BitVec.ofNat w b
      else if a = SBase + 31 then BitVec.ofNat w (intW ⟨b, hb⟩)
      else m a
    have d1 := detExec_branchLt_false (st := s1) hh h51 (by simp [s1, hr3, ha5])
    have d2 := detExec_loadImm (st := { s1 with pc := pcTLoop + 52 }) hh h52
    set s3 := { s1 with pc := pcTLoop + 53, regs := Function.update s1.regs 0 (BitVec.ofNat w 4) }
    have d3 := detExec_storeVar (by decide) h53 s3 rfl hh (by simpa [s3, s1] using hr7) (by omega)
    set s4 := { s3 with pc := pcTLoop + 56, regs := Function.update s3.regs 6 (BitVec.ofNat w (SBase + 23)), mem := Function.update m (SBase + 23) (s3.regs 0) }
    have d4 := detExec_storeVar (by decide) h56 s4 rfl hh (by simpa [s4, s3, s1] using hr7) (by omega)
    set s5 := { s4 with pc := pcTLoop + 59, regs := Function.update s4.regs 6 (BitVec.ofNat w (SBase + 30)), mem := Function.update s4.mem (SBase + 30) (s4.regs 4) }
    have d5 := detExec_loadVar (by decide) (by decide) h59 s5 rfl hh (by simpa [s5, s4, s3, s1] using hr7) (by omega)
    set s6 := { s5 with pc := pcTLoop + 62, regs := Function.update (Function.update s5.regs 6 (BitVec.ofNat w (SBase + 21))) 1 (s5.mem (SBase + 21)) }
    have hs6r1 : s6.regs 1 = BitVec.ofNat w intWBase := by simp [s6, s5, s4, hm21]
    have d6 := detExec_add (st := s6) hh h62
    set s7 := { s6 with pc := pcTLoop + 63, regs := Function.update s6.regs 1 (s6.regs 1 + s6.regs 4) }
    have hs7r1 : s7.regs 1 = BitVec.ofNat w (intWBase + b) := by
      have h4' : s6.regs 4 = BitVec.ofNat w b := by simp [s6, s5, s4, s3, s1, hr4]
      dsimp only [s7]; rw [Function.update_self, hs6r1, h4', bv_ofNat_add]
    have d7 := detExec_loadMem (st := s7) hh h63
    set s8 := { s7 with pc := pcTLoop + 64, regs := Function.update s7.regs 0 (s7.mem (s7.regs 1).toNat) }
    have hs8r0 : s8.regs 0 = BitVec.ofNat w (intW ⟨b, hb⟩) := by
      dsimp only [s8]; rw [Function.update_self, hs7r1, bv_toNat_ofNat_lt (by omega : intWBase + b < 2 ^ w)]
      change s5.mem (intWBase + b) = _
      simp [s5, s4, show intWBase + b ≠ SBase + 30 by omega, show intWBase + b ≠ SBase + 23 by omega]
      exact hmInt ⟨b, hb⟩
    have d8 := detExec_storeVar (by decide) h64 s8 rfl hh (by simpa [s8, s7, s6, s5, s4, s3, s1] using hr7) (by omega)
    have hm4Eq : Function.update s8.mem (SBase + 31) (s8.regs 0) = m4 := by
      funext a
      by_cases h31' : a = SBase + 31; · subst h31'; simp [hs8r0, m4]
      by_cases h30' : a = SBase + 30; · subst h30'; simp [s8, s7, s6, s5, s4, s3, s1, hr4, m4]
      by_cases h23' : a = SBase + 23; · subst h23'; simp [s8, s7, s6, s5, s4, s3, m4]
      simp [s8, s7, s6, s5, s4, m4, h31', h30', h23']
    refine ⟨Function.update s8.regs 6 (BitVec.ofNat w (SBase + 31)),
      by simp [s8, s7, s6, s5, s4, s3, s1, hr7], ?_⟩
    have dall := (((((((d0.trans d1).trans d2).trans d3).trans d4).trans d5).trans d6).trans d7).trans d8
    have hseq : { s8 with pc := pcTLoop + 67, regs := Function.update s8.regs 6 (BitVec.ofNat w (SBase + 31)), mem := Function.update s8.mem (SBase + 31) (s8.regs 0) } =
        { st with pc := pcTLoop + 67, regs := Function.update s8.regs 6 (BitVec.ofNat w (SBase + 31)), mem := m4 } := by
      cases st; dsimp only [s8, s7, s6, s5, s4, s3, s1]; rw [hm4Eq]
    exact hseq ▸ dall
  · intro ha5
    have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    have d1 : DetExec prog 1 s1 { s1 with pc := pcT5 } :=
      detExec_branchLt_true hh h51 (by simp [s1, hr3, ha5, bv_toNat_ofNat_lt h1lt])
    exact ⟨s1.regs, by simp [s1, hr4], by simp [s1, hr7], d0.trans d1⟩

/-- Prefix of `phase4EmitT5A` (`pcT5 → pcT5 + 23`, `23` steps): sets `pkt[0] := 5`,
`rem := outerW b`, `tmp2 := ζBufBase + outerWordOff b`. -/
private lemma phase4EmitT5Init_spec {w : ℕ}
    {prog : RAMProgram} {pcTLoop pcT5 SBase outerWPtr ζBufBase numOuter : ℕ}
    (outerW : Fin numOuter → ℕ) (b : Fin numOuter)
    (hAtT5A : progAt prog pcT5 (phase4EmitT5A pcTLoop pcT5))
    (hOuterEnd : outerWPtr + numOuter ≤ SBase)
    (hZBase : SBase + 32 + numOuter ≤ ζBufBase)
    (hZEnd : ζBufBase + outerWordOff w outerW numOuter < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr4 : r 4 = BitVec.ofNat w b.1) (hr7 : r 7 = BitVec.ofNat w SBase)
    (hm3 : m (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hm5 : m (SBase + 5) = BitVec.ofNat w ζBufBase)
    (hmOW : m (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (hmOff : m (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) :
    let m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 23 then BitVec.ofNat w 5
      else if a = SBase + 18 then BitVec.ofNat w (outerW b)
      else if a = SBase + 22 then BitVec.ofNat w (ζBufBase + outerWordOff w outerW b.1)
      else m a
    ∃ r1, r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 23 { st with pc := pcT5, regs := r, mem := m }
        { st with pc := pcT5 + 23, regs := r1, mem := m1 } := by
  dsimp only
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 23 then BitVec.ofNat w 5
    else if a = SBase + 18 then BitVec.ofNat w (outerW b)
    else if a = SBase + 22 then BitVec.ofNat w (ζBufBase + outerWordOff w outerW b.1)
    else m a
  have hOffLe : outerWordOff w outerW b.1 ≤ outerWordOff w outerW numOuter := by
    have := outerWordOff_add_le w outerW b; omega
  obtain ⟨h0, h⟩ := progAt_cons_peel hAtT5A
  obtain ⟨h1, h⟩ := progAt_peel h (by rfl : (storeVar 23 0).length = 3)
  obtain ⟨h4, h⟩ := progAt_peel h (by rfl : (loadVar 1 3).length = 3)
  obtain ⟨h7, h⟩ := progAt_cons_peel h; obtain ⟨h8, h⟩ := progAt_cons_peel h
  obtain ⟨h9, h⟩ := progAt_peel h (by rfl : (storeVar 18 0).length = 3)
  obtain ⟨h12, h⟩ := progAt_cons_peel h; obtain ⟨h13, h⟩ := progAt_cons_peel h
  obtain ⟨h14, h⟩ := progAt_cons_peel h; obtain ⟨h15, h⟩ := progAt_cons_peel h
  obtain ⟨h16, h⟩ := progAt_peel h (by rfl : (loadVar 2 5).length = 3)
  obtain ⟨h19, h⟩ := progAt_cons_peel h
  obtain ⟨h20, _⟩ := progAt_peel h (by rfl : (storeVar 22 2).length = 3)
  -- Sub-chunk A (`12` steps): `pcT5 → pcT5 + 12`
  set mA := fun a => if a = SBase + 23 then BitVec.ofNat w 5 else if a = SBase + 18 then BitVec.ofNat w (outerW b) else m a
  have hA : ∃ rA, rA 4 = BitVec.ofNat w b.1 ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 12 { st with pc := pcT5, regs := r, mem := m } { st with pc := pcT5 + 12, regs := rA, mem := mA } := by
    have d0 := detExec_loadImm (st := { st with pc := pcT5, regs := r, mem := m }) hh h0
    set s1 := { st with pc := pcT5 + 1, regs := Function.update r 0 (BitVec.ofNat w 5), mem := m }
    have d1 := detExec_storeVar (by decide) h1 s1 rfl hh (by simpa [s1] using hr7) (by omega)
    set s2 := { s1 with pc := pcT5 + 4, regs := Function.update s1.regs 6 (BitVec.ofNat w (SBase + 23)), mem := Function.update m (SBase + 23) (s1.regs 0) }
    have d2 := detExec_loadVar (by decide) (by decide) h4 s2 rfl hh (by simpa [s2, s1] using hr7) (by omega)
    set s3 := { s2 with pc := pcT5 + 7, regs := Function.update (Function.update s2.regs 6 (BitVec.ofNat w (SBase + 3))) 1 (s2.mem (SBase + 3)) }
    have hs3r1 : s3.regs 1 = BitVec.ofNat w outerWPtr := by simp [s3, s2, hm3]
    have d3 := detExec_add (st := s3) hh h7
    set s4 := { s3 with pc := pcT5 + 8, regs := Function.update s3.regs 1 (s3.regs 1 + s3.regs 4) }
    have hs4r1 : s4.regs 1 = BitVec.ofNat w (outerWPtr + b.1) := by
      have h4' : s3.regs 4 = BitVec.ofNat w b.1 := by simp [s3, s2, s1, hr4]
      dsimp only [s4]; rw [Function.update_self, hs3r1, h4', bv_ofNat_add]
    have d4 := detExec_loadMem (st := s4) hh h8
    set s5 := { s4 with pc := pcT5 + 9, regs := Function.update s4.regs 0 (s4.mem (s4.regs 1).toNat) }
    have hs5r0 : s5.regs 0 = BitVec.ofNat w (outerW b) := by
      dsimp only [s5]; rw [Function.update_self, hs4r1, bv_toNat_ofNat_lt (by have := b.2; omega)]
      change s2.mem (outerWPtr + b.1) = _
      simp [s2, show outerWPtr + b.1 ≠ SBase + 23 by have := b.2; omega, hmOW]
    have d5 := detExec_storeVar (by decide) h9 s5 rfl hh (by simpa [s5, s4, s3, s2, s1] using hr7) (by omega)
    have hmAEq : Function.update s5.mem (SBase + 18) (s5.regs 0) = mA := by
      funext a
      by_cases h18 : a = SBase + 18; · subst h18; simp [hs5r0, mA]
      by_cases h23 : a = SBase + 23; · subst h23; simp [s5, s4, s3, s2, s1, mA]
      simp [s5, s4, s3, s2, mA, h18, h23]
    refine ⟨Function.update s5.regs 6 (BitVec.ofNat w (SBase + 18)),
      by simp [s5, s4, s3, s2, s1, hr4], by simp [s5, s4, s3, s2, s1, hr7], ?_⟩
    have dall := ((((d0.trans d1).trans d2).trans d3).trans d4).trans d5
    have hseq : { s5 with pc := pcT5 + 12, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 18)), mem := Function.update s5.mem (SBase + 18) (s5.regs 0) } =
        { st with pc := pcT5 + 12, regs := Function.update s5.regs 6 (BitVec.ofNat w (SBase + 18)), mem := mA } := by
      cases st; dsimp only [s5, s4, s3, s2, s1]; rw [hmAEq]
    exact hseq ▸ dall
  obtain ⟨rA, hrA4, hrA7, dA⟩ := hA
  -- Sub-chunk B (`11` steps): `pcT5 + 12 → pcT5 + 23`
  have d6 := detExec_loadImm (st := { st with pc := pcT5 + 12, regs := rA, mem := mA }) hh h12
  set u1 := { st with pc := pcT5 + 13, regs := Function.update rA 2 (BitVec.ofNat w 32), mem := mA }
  have d7 := detExec_add (st := u1) hh h13
  set u2 := { u1 with pc := pcT5 + 14, regs := Function.update u1.regs 2 (u1.regs 7 + u1.regs 2) }
  have hu2r2 : u2.regs 2 = BitVec.ofNat w (SBase + 32) := by simp [u2, u1, hrA7, bv_ofNat_add]
  have d8 := detExec_add (st := u2) hh h14
  set u3 := { u2 with pc := pcT5 + 15, regs := Function.update u2.regs 2 (u2.regs 2 + u2.regs 4) }
  have hu3r2 : u3.regs 2 = BitVec.ofNat w (SBase + 32 + b.1) := by
    have h4' : u2.regs 4 = BitVec.ofNat w b.1 := by simp [u2, u1, hrA4]
    dsimp only [u3]; rw [Function.update_self, hu2r2, h4', bv_ofNat_add]
  have d9 := detExec_loadMem (st := u3) hh h15
  set u4 := { u3 with pc := pcT5 + 16, regs := Function.update u3.regs 1 (mA (u3.regs 2).toNat) }
  have hu4r1 : u4.regs 1 = BitVec.ofNat w (outerWordOff w outerW b.1) := by
    dsimp only [u4]; rw [Function.update_self, hu3r2, bv_toNat_ofNat_lt (by have := b.2; omega)]
    simp [mA, show SBase + 32 + b.1 ≠ SBase + 23 by omega, show SBase + 32 + b.1 ≠ SBase + 18 by omega, hmOff]
  have d10 := detExec_loadVar (by decide) (by decide) h16 u4 rfl hh (by simpa [u4, u3, u2, u1] using hrA7) (by omega)
  set u5 := { u4 with pc := pcT5 + 19, regs := Function.update (Function.update u4.regs 6 (BitVec.ofNat w (SBase + 5))) 2 (mA (SBase + 5)) }
  have hu5r2 : u5.regs 2 = BitVec.ofNat w ζBufBase := by simp [u5, mA, hm5]
  have d11 := detExec_add (st := u5) hh h19
  set u6 := { u5 with pc := pcT5 + 20, regs := Function.update u5.regs 2 (u5.regs 2 + u5.regs 1) }
  have hu6r2 : u6.regs 2 = BitVec.ofNat w (ζBufBase + outerWordOff w outerW b.1) := by
    have h1' : u5.regs 1 = BitVec.ofNat w (outerWordOff w outerW b.1) := by simp [u5, hu4r1]
    dsimp only [u6]; rw [Function.update_self, hu5r2, h1', bv_ofNat_add]
  have d12 := detExec_storeVar (by decide) h20 u6 rfl hh (by simpa [u6, u5, u4, u3, u2, u1] using hrA7) (by omega)
  have hm1Eq : Function.update mA (SBase + 22) (u6.regs 2) = m1 := by
    funext a
    by_cases h22 : a = SBase + 22; · subst h22; simp [hu6r2, m1]
    simp [mA, m1, h22]
  refine ⟨Function.update u6.regs 6 (BitVec.ofNat w (SBase + 22)),
    by simp [u6, u5, u4, u3, u2, u1, hrA7], ?_⟩
  have dB := (((((d6.trans d7).trans d8).trans d9).trans d10).trans d11).trans d12
  have hseq : { u6 with pc := pcT5 + 23, regs := Function.update u6.regs 6 (BitVec.ofNat w (SBase + 22)), mem := Function.update mA (SBase + 22) (u6.regs 2) } =
      { st with pc := pcT5 + 23, regs := Function.update u6.regs 6 (BitVec.ofNat w (SBase + 22)), mem := m1 } := by
    cases st; dsimp only [u6, u5, u4, u3, u2, u1]; rw [hm1Eq]
  exact dA.trans (hseq ▸ dB)

/-- One body step of `phase4EmitT5A` (`pcT5 + 23 → pcT5 + 51`, `≤ 25` steps) when `0 < rem`,
plus exit (`8` steps → `pcTLoop`) when `rem = 0`. -/
private lemma phase4EmitT5Body_spec {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pcTLoop pcT5 SBase memBound rem ζPtr : ℕ}
    (ζWord : BitVec w)
    (hAtT5A : progAt prog pcT5 (phase4EmitT5A pcTLoop pcT5))
    (hDisj : memBound + 19 ≤ SBase) (hSBw : SBase + 32 < 2 ^ w)
    (hRemLt : rem < 2 ^ w) (hZPtrGe : SBase + 32 ≤ ζPtr) (hZPtrLt : ζPtr < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : r 7 = BitVec.ofNat w SBase)
    (hmB : m SBase = BitVec.ofNat w memBound)
    (hmW : m (memBound + 7) = BitVec.ofNat w w)
    (hm18 : m (SBase + 18) = BitVec.ofNat w rem)
    (hm22 : m (SBase + 22) = BitVec.ofNat w ζPtr)
    (hmZ : 0 < rem → m ζPtr = ζWord) :
    (rem = 0 →
      ∃ r', r' 7 = BitVec.ofNat w SBase ∧
        DetExec prog 8 { st with pc := pcT5 + 23, regs := r, mem := m }
          { st with pc := pcTLoop, regs := r', mem := m }) ∧
    (0 < rem →
      let subLen := min w rem
      let m1 : ℕ → BitVec w := fun a =>
        if a = SBase + 30 then BitVec.ofNat w subLen
        else if a = SBase + 31 then ζWord
        else m a
      ∃ k r', k ≤ 25 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec prog k { st with pc := pcT5 + 23, regs := r, mem := m }
          { st with pc := pcT5 + 51, regs := r', mem := m1 }) := by
  obtain ⟨_, h⟩ := progAt_cons_peel hAtT5A
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 23 0).length = 3)
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 1 3).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 18 0).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_cons_peel h; obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (loadVar 2 5).length = 3)
  obtain ⟨_, h⟩ := progAt_cons_peel h
  obtain ⟨_, h⟩ := progAt_peel h (by rfl : (storeVar 22 2).length = 3)
  obtain ⟨h23, h⟩ := progAt_peel h (by rfl : (loadVar 0 18).length = 3)
  obtain ⟨h26, h⟩ := progAt_cons_peel h; obtain ⟨h27, h⟩ := progAt_cons_peel h
  obtain ⟨h28, h⟩ := progAt_peel h (by rfl : (jmp pcTLoop).length = 3)
  obtain ⟨h31, h⟩ := progAt_peel h (by rfl : (loadTape 2 7).length = 4)
  obtain ⟨h35, h⟩ := progAt_cons_peel h; obtain ⟨h36, h⟩ := progAt_cons_peel h
  obtain ⟨h37, h⟩ := progAt_peel h (by rfl : (jmp (pcT5 + 41)).length = 3)
  obtain ⟨h40, h⟩ := progAt_cons_peel h
  obtain ⟨h41, h⟩ := progAt_peel h (by rfl : (storeVar 30 3).length = 3)
  obtain ⟨h44, h⟩ := progAt_peel h (by rfl : (loadVar 2 22).length = 3)
  obtain ⟨h47, h48⟩ := progAt_cons_peel h
  have d0 := detExec_loadVar (by decide) (by decide) h23 { st with pc := pcT5 + 23, regs := r, mem := m } rfl hh hr7 (by omega)
  set s1 := { st with pc := pcT5 + 26, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 18))) 0 (m (SBase + 18)), mem := m }
  have d1 := detExec_loadImm (st := s1) hh h26
  set s2 := { s1 with pc := pcT5 + 27, regs := Function.update s1.regs 1 (BitVec.ofNat w 0) }
  constructor
  · intro h0
    have d2 := detExec_branchLt_false (st := s2) hh h27 (by simp [s2, s1, hm18, h0])
    have d3 := detExec_jmp (by omega) h28 { s2 with pc := pcT5 + 28 } rfl hh
    exact ⟨Function.update (Function.update s2.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
      by simp [s2, s1, hr7], ((d0.trans d1).trans d2).trans d3⟩
  · intro hpos
    dsimp only
    set subLen := min w rem
    set m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 30 then BitVec.ofNat w subLen
      else if a = SBase + 31 then ζWord
      else m a
    have d2 : DetExec prog 1 s2 { s2 with pc := pcT5 + 31 } :=
      detExec_branchLt_true hh h27 (by simp [s2, s1, hm18, bv_toNat_ofNat_lt hRemLt, hpos])
    have d3 := detExec_loadTape (by decide) (by decide) h31 { s2 with pc := pcT5 + 31 } rfl hh
      (by simpa [s2, s1] using hr7) (by omega) hmB (by omega)
    set s4 := { s2 with pc := pcT5 + 35, regs := Function.update (Function.update s2.regs 6 (BitVec.ofNat w (memBound + 7))) 2 (m (memBound + 7)) }
    have hs4r0 : s4.regs 0 = BitVec.ofNat w rem := by simp [s4, s2, s1, hm18]
    have hs4r1 : s4.regs 1 = BitVec.ofNat w 0 := by simp [s4, s2]
    have hs4r2 : s4.regs 2 = BitVec.ofNat w w := by simp [s4, hmW]
    have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
    have hSub : ∃ k1 rM, k1 ≤ 5 ∧ rM 3 = BitVec.ofNat w subLen ∧ rM 7 = BitVec.ofNat w SBase ∧
        DetExec prog k1 s4 { st with pc := pcT5 + 41, regs := rM, mem := m } := by
      by_cases hlt : rem < w
      · have hsub : subLen = rem := min_eq_right (le_of_lt hlt)
        have d4 : DetExec prog 1 s4 { s4 with pc := pcT5 + 40 } :=
          detExec_branchLt_true hh h35 (by rw [hs4r0, hs4r2, bv_toNat_ofNat_lt hRemLt, bv_toNat_ofNat_lt hwlt]; exact hlt)
        have d5 := detExec_add (st := { s4 with pc := pcT5 + 40 }) hh h40
        refine ⟨2, Function.update s4.regs 3 (s4.regs 0 + s4.regs 1), by omega,
          by rw [Function.update_self, hs4r0, hs4r1, bv_ofNat_add, add_zero, hsub],
          by simp [s4, s2, s1, hr7], d4.trans d5⟩
      · have hsub : subLen = w := min_eq_left (by omega)
        have d4 := detExec_branchLt_false (st := s4) hh h35 (by rw [hs4r0, hs4r2, bv_toNat_ofNat_lt hRemLt, bv_toNat_ofNat_lt hwlt]; exact hlt)
        have d5 := detExec_add (st := { s4 with pc := pcT5 + 36 }) hh h36
        set s6 := { s4 with pc := pcT5 + 37, regs := Function.update s4.regs 3 (s4.regs 2 + s4.regs 1) }
        have d6 := detExec_jmp (by omega) h37 s6 rfl hh
        refine ⟨5, Function.update (Function.update s6.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), by omega,
          by simp [s6, hs4r2, hs4r1, hsub],
          by simp [s6, s4, s2, s1, hr7], (d4.trans d5).trans d6⟩
    obtain ⟨k1, rM, hk1, hrM3, hrM7, dSub⟩ := hSub
    have d7 := detExec_storeVar (by decide) h41 { st with pc := pcT5 + 41, regs := rM, mem := m } rfl hh hrM7 (by omega)
    set s8 := { st with pc := pcT5 + 44, regs := Function.update rM 6 (BitVec.ofNat w (SBase + 30)), mem := Function.update m (SBase + 30) (rM 3) }
    have d8 := detExec_loadVar (by decide) (by decide) h44 s8 rfl hh (by simpa [s8] using hrM7) (by omega)
    set s9 := { s8 with pc := pcT5 + 47, regs := Function.update (Function.update s8.regs 6 (BitVec.ofNat w (SBase + 22))) 2 (s8.mem (SBase + 22)) }
    have hs9r2 : s9.regs 2 = BitVec.ofNat w ζPtr := by simp [s9, s8, hm22]
    have d9 := detExec_loadMem (st := s9) hh h47
    set s10 := { s9 with pc := pcT5 + 48, regs := Function.update s9.regs 0 (s9.mem (s9.regs 2).toNat) }
    have hs10r0 : s10.regs 0 = ζWord := by
      dsimp only [s10]; rw [Function.update_self, hs9r2, bv_toNat_ofNat_lt hZPtrLt]
      change s8.mem ζPtr = ζWord; simp [s8, show ζPtr ≠ SBase + 30 by omega, hmZ hpos]
    have d10 := detExec_storeVar (by decide) h48 s10 rfl hh (by simpa [s10, s9, s8] using hrM7) (by omega)
    have hm1Eq : Function.update s10.mem (SBase + 31) (s10.regs 0) = m1 := by
      funext a
      by_cases h31' : a = SBase + 31; · subst h31'; simp [hs10r0, m1]
      by_cases h30' : a = SBase + 30; · subst h30'; simp [s10, s9, s8, hrM3, m1]
      simp [s10, s9, s8, m1, h31', h30']
    refine ⟨9 + k1 + 10, Function.update s10.regs 6 (BitVec.ofNat w (SBase + 31)), by omega,
      by simp [s10, s9, s8, hrM7], ?_⟩
    have dTail := ((d7.trans d8).trans d9).trans d10
    have hseq : { s10 with pc := pcT5 + 51, regs := Function.update s10.regs 6 (BitVec.ofNat w (SBase + 31)), mem := Function.update s10.mem (SBase + 31) (s10.regs 0) } =
        { st with pc := pcT5 + 51, regs := Function.update s10.regs 6 (BitVec.ofNat w (SBase + 31)), mem := m1 } := by
      cases st; dsimp only [s10, s9, s8]; rw [hm1Eq]
    exact ((((d0.trans d1).trans d2).trans d3).trans dSub).trans (hseq ▸ dTail)

/-- `phase4EmitT5B` (`pcT5 + 94 → pcT5 + 23`, `28` steps): updates `rem -= subLen`, `pkt[6] += subLen`, `tmp2 += 1`. -/
private lemma phase4EmitT5B_spec {w : ℕ} (hw : 1 ≤ w)
    {prog : RAMProgram} {pcT5 SBase rem subLen curOff ζPtr : ℕ}
    (hAtT5B : progAt prog (pcT5 + 94) (phase4EmitT5B pcT5))
    (hSBw : SBase + 32 < 2 ^ w) (hSubLe : subLen ≤ rem) (hRemLt : rem < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (r : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : r 7 = BitVec.ofNat w SBase)
    (hm18 : m (SBase + 18) = BitVec.ofNat w rem)
    (hm22 : m (SBase + 22) = BitVec.ofNat w ζPtr)
    (hm29 : m (SBase + 29) = BitVec.ofNat w curOff)
    (hm30 : m (SBase + 30) = BitVec.ofNat w subLen) :
    let m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 18 then BitVec.ofNat w (rem - subLen)
      else if a = SBase + 29 then BitVec.ofNat w (curOff + subLen)
      else if a = SBase + 22 then BitVec.ofNat w (ζPtr + 1)
      else m a
    ∃ r1, r1 7 = BitVec.ofNat w SBase ∧
      DetExec prog 28 { st with pc := pcT5 + 94, regs := r, mem := m }
        { st with pc := pcT5 + 23, regs := r1, mem := m1 } := by
  dsimp only
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 18 then BitVec.ofNat w (rem - subLen)
    else if a = SBase + 29 then BitVec.ofNat w (curOff + subLen)
    else if a = SBase + 22 then BitVec.ofNat w (ζPtr + 1)
    else m a
  set pcB := pcT5 + 94
  obtain ⟨h0, h⟩ := progAt_peel hAtT5B (by rfl : (loadVar 3 30).length = 3)
  obtain ⟨h3, h⟩ := progAt_peel h (by rfl : (loadVar 0 18).length = 3)
  obtain ⟨h6, h⟩ := progAt_cons_peel h
  obtain ⟨h7, h⟩ := progAt_peel h (by rfl : (storeVar 18 0).length = 3)
  obtain ⟨h10, h⟩ := progAt_peel h (by rfl : (loadVar 0 29).length = 3)
  obtain ⟨h13, h⟩ := progAt_cons_peel h
  obtain ⟨h14, h⟩ := progAt_peel h (by rfl : (storeVar 29 0).length = 3)
  obtain ⟨h17, h⟩ := progAt_peel h (by rfl : (loadVar 2 22).length = 3)
  obtain ⟨h20, h⟩ := progAt_cons_peel h; obtain ⟨h21, h⟩ := progAt_cons_peel h
  obtain ⟨h22, h25⟩ := progAt_peel h (by rfl : (storeVar 22 2).length = 3)
  -- Sub-chunk A (`10` steps): `pcB → pcB + 10`
  set mA := Function.update m (SBase + 18) (BitVec.ofNat w (rem - subLen))
  have hA : ∃ rA, rA 3 = BitVec.ofNat w subLen ∧ rA 7 = BitVec.ofNat w SBase ∧
      DetExec prog 10 { st with pc := pcB, regs := r, mem := m } { st with pc := pcB + 10, regs := rA, mem := mA } := by
    have d0 := detExec_loadVar (by decide) (by decide) h0 { st with pc := pcB, regs := r, mem := m } rfl hh hr7 (by omega)
    set s1 := { st with pc := pcB + 3, regs := Function.update (Function.update r 6 (BitVec.ofNat w (SBase + 30))) 3 (m (SBase + 30)), mem := m }
    have d1 := detExec_loadVar (by decide) (by decide) h3 s1 rfl hh (by simpa [s1] using hr7) (by omega)
    set s2 := { s1 with pc := pcB + 6, regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 18))) 0 (s1.mem (SBase + 18)) }
    have d2 := detExec_sub (st := s2) hh h6
    set s3 := { s2 with pc := pcB + 7, regs := Function.update s2.regs 0 (s2.regs 0 - s2.regs 3) }
    have hs3r0 : s3.regs 0 = BitVec.ofNat w (rem - subLen) := by
      have h0' : s2.regs 0 = BitVec.ofNat w rem := by simp [s2, s1, hm18]
      have h3' : s2.regs 3 = BitVec.ofNat w subLen := by simp [s2, s1, hm30]
      dsimp only [s3]; rw [Function.update_self, h0', h3', bv_ofNat_sub hSubLe hRemLt]
    have d3 := detExec_storeVar (by decide) h7 s3 rfl hh (by simpa [s3, s2, s1] using hr7) (by omega)
    refine ⟨Function.update s3.regs 6 (BitVec.ofNat w (SBase + 18)),
      by simp [s3, s2, s1, hm30], by simp [s3, s2, s1, hr7], ?_⟩
    have dall := ((d0.trans d1).trans d2).trans d3
    rw [hs3r0] at dall; exact dall
  obtain ⟨rA, hrA3, hrA7, dA⟩ := hA
  -- Sub-chunk B (`18` steps): `pcB + 10 → pcT5 + 23`
  have d4 := detExec_loadVar (by decide) (by decide) h10 { st with pc := pcB + 10, regs := rA, mem := mA } rfl hh hrA7 (by omega)
  set s5 := { st with pc := pcB + 13, regs := Function.update (Function.update rA 6 (BitVec.ofNat w (SBase + 29))) 0 (mA (SBase + 29)), mem := mA }
  have d5 := detExec_add (st := s5) hh h13
  set s6 := { s5 with pc := pcB + 14, regs := Function.update s5.regs 0 (s5.regs 0 + s5.regs 3) }
  have hs6r0 : s6.regs 0 = BitVec.ofNat w (curOff + subLen) := by
    have h0' : s5.regs 0 = BitVec.ofNat w curOff := by simp [s5, mA, hm29]
    have h3' : s5.regs 3 = BitVec.ofNat w subLen := by simp [s5, hrA3]
    dsimp only [s6]; rw [Function.update_self, h0', h3', bv_ofNat_add]
  have d6 := detExec_storeVar (by decide) h14 s6 rfl hh (by simpa [s6, s5] using hrA7) (by omega)
  set s7 := { s6 with pc := pcB + 17, regs := Function.update s6.regs 6 (BitVec.ofNat w (SBase + 29)), mem := Function.update mA (SBase + 29) (s6.regs 0) }
  have d7 := detExec_loadVar (by decide) (by decide) h17 s7 rfl hh (by simpa [s7, s6, s5] using hrA7) (by omega)
  set s8 := { s7 with pc := pcB + 20, regs := Function.update (Function.update s7.regs 6 (BitVec.ofNat w (SBase + 22))) 2 (s7.mem (SBase + 22)) }
  have d8 := detExec_loadImm (st := s8) hh h20
  set s9 := { s8 with pc := pcB + 21, regs := Function.update s8.regs 5 (BitVec.ofNat w 1) }
  have d9 := detExec_add (st := s9) hh h21
  set s10 := { s9 with pc := pcB + 22, regs := Function.update s9.regs 2 (s9.regs 2 + s9.regs 5) }
  have hs10r2 : s10.regs 2 = BitVec.ofNat w (ζPtr + 1) := by
    have h2' : s9.regs 2 = BitVec.ofNat w ζPtr := by simp [s9, s8, s7, mA, hm22]
    dsimp only [s10]; rw [Function.update_self, h2']; simp [s9, bv_ofNat_add]
  have d10 := detExec_storeVar (by decide) h22 s10 rfl hh (by simpa [s10, s9, s8, s7, s6, s5] using hrA7) (by omega)
  set s11 := { s10 with pc := pcB + 25, regs := Function.update s10.regs 6 (BitVec.ofNat w (SBase + 22)), mem := Function.update s10.mem (SBase + 22) (s10.regs 2) }
  have d11 := detExec_jmp hw h25 s11 rfl hh
  have hm1Eq : s11.mem = m1 := by
    funext a
    by_cases h22' : a = SBase + 22; · subst h22'; simp [s11, hs10r2, m1]
    by_cases h29' : a = SBase + 29; · subst h29'; simp [s11, s10, s9, s8, s7, hs6r0, m1]
    by_cases h18' : a = SBase + 18; · subst h18'; simp [s11, s10, s9, s8, s7, mA, m1]
    simp [s11, s10, s9, s8, s7, mA, m1, h22', h29', h18']
  refine ⟨Function.update (Function.update s11.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
    by simp [s11, s10, s9, s8, s7, s6, s5, hrA7], ?_⟩
  have dB := (((((((d4.trans d5).trans d6).trans d7).trans d8).trans d9).trans d10).trans d11)
  have hseq : { s11 with pc := pcT5 + 23, regs := Function.update (Function.update s11.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } =
      { st with pc := pcT5 + 23, regs := Function.update (Function.update s11.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), mem := m1 } := by
    cases st; dsimp only; rw [hm1Eq]
  exact dA.trans (hseq ▸ dB)

/-- Type-5 inner loop (`pcT5 + 23 → pcTLoop`), emitting `k = (aw - s₀ * w + w - 1) / w` slice packets. -/
private lemma phase4EmitT5Loop_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcTLoop pcT5 SBase memBound ζBufBase numOuter c a0 a1 a2 a3 a4 : ℕ}
    (outerW : Fin numOuter → ℕ)
    (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool) (b : Fin numOuter)
    (hAtT5A : progAt prog pcT5 (phase4EmitT5A pcTLoop pcT5))
    (hAtEP : progAt prog (pcT5 + 51) (emitPktProg (pcT5 + 51)))
    (hAtT5B : progAt prog (pcT5 + 94) (phase4EmitT5B pcT5))
    (hDisj : memBound + 19 ≤ SBase)
    (hZBase : SBase + 32 + numOuter ≤ ζBufBase)
    (hOffBound : a4 + outerW b < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmZ : ∀ s : Fin (outerNumWords w outerW b),
      st.mem (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) :
    ∀ (k s₀ curP bp : ℕ),
      s₀ + k = outerNumWords w outerW b →
      ζBufBase + outerWordOff w outerW numOuter ≤ bp →
      bp + k * (10 * w) < 2 ^ w → curP + k < 2 ^ w →
      ∀ (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
        r 7 = BitVec.ofNat w SBase →
        m (SBase + 10) = BitVec.ofNat w curP →
        m (SBase + 12) = BitVec.ofNat w bp →
        m (SBase + 18) = BitVec.ofNat w (outerW b - s₀ * w) →
        m (SBase + 22) = BitVec.ofNat w (ζBufBase + outerWordOff w outerW b.1 + s₀) →
        m (SBase + 23) = BitVec.ofNat w 5 →
        m (SBase + 24) = BitVec.ofNat w c →
        m (SBase + 25) = BitVec.ofNat w a0 →
        m (SBase + 26) = BitVec.ofNat w a1 →
        m (SBase + 27) = BitVec.ofNat w a2 →
        m (SBase + 28) = BitVec.ofNat w a3 →
        (0 < k → m (SBase + 29) = BitVec.ofNat w (a4 + s₀ * w)) →
        (∀ a, a < SBase → m a = st.mem a) →
        (∀ a, SBase + 32 ≤ a → a < ζBufBase + outerWordOff w outerW numOuter → m a = st.mem a) →
        m SBase = BitVec.ofNat w memBound →
        let Lrem : List (Fin 10 → BitVec w) := List.ofFn fun i : Fin k =>
          let s := s₀ + i.1
          mkPkt w 5 c a0 a1 a2 a3 (a4 + s * w) (min w (outerW b - s * w)) (sliceWord (ζ b) s)
        ∃ steps r' m',
          steps ≤ (150 * w + 53) * k + 8 ∧
          r' 7 = BitVec.ofNat w SBase ∧
          m' (SBase + 10) = BitVec.ofNat w (curP + k) ∧
          m' (SBase + 12) = BitVec.ofNat w (bp + k * (10 * w)) ∧
          m' (SBase + 16) = m (SBase + 16) ∧
          m' (SBase + 17) = m (SBase + 17) ∧
          m' (SBase + 20) = m (SBase + 20) ∧
          m' (SBase + 21) = m (SBase + 21) ∧
          m' (SBase + 24) = BitVec.ofNat w c ∧
          (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bp Lrem m a) ∧
          DetExec prog steps { st with pc := pcT5 + 23, regs := r, mem := m }
            { st with pc := pcTLoop, regs := r', mem := m' } := by
  have hOffAdd := outerWordOff_add_le w outerW b
  intro k
  induction k with
  | zero =>
    intro s₀ curP bp hsk hBPge hBPLt _ r m hr7m hm10 hm12 hm18 hm22 _ hm24 _ _ _ _ _ hpres _ hmBm
    dsimp only
    have hrem0 : outerW b - s₀ * w = 0 := by
      have hs : s₀ = (outerW b + w - 1) / w := by simpa [outerNumWords] using hsk
      have hge : outerW b ≤ s₀ * w := by
        rw [hs]
        have hmod := Nat.div_add_mod (outerW b + w - 1) w
        have hlt : (outerW b + w - 1) % w < w := Nat.mod_lt _ (by omega)
        have : w * ((outerW b + w - 1) / w) = ((outerW b + w - 1) / w) * w := mul_comm _ _
        omega
      omega
    have hBodyBoth := phase4EmitT5Body_spec hw (ζWord := 0) hAtT5A hDisj (by omega) (by omega) (by omega)
      (by have : outerWordOff w outerW b.1 + s₀ ≤ outerWordOff w outerW numOuter := by omega
          omega)
      st hh r m hr7m hmBm (by rw [hpres _ (by omega)]; exact hmW) hm18 hm22 (fun h => by omega)
    obtain ⟨r', hr7', d0⟩ := hBodyBoth.1 hrem0
    refine ⟨8, r', m, by omega, hr7', by simpa using hm10, by simpa using hm12, rfl, rfl, rfl, rfl, hm24,
      fun a _ _ _ => by simp [emitListMem_nil], d0⟩
  | succ k ih =>
    intro s₀ curP bp hsk hBPge hBPLt hCurLt r m hr7m hm10 hm12 hm18 hm22 hm23 hm24 hm25 hm26 hm27 hm28 hm29k hpres hpresZ hmBm
    dsimp only
    have hm29 : m (SBase + 29) = BitVec.ofNat w (a4 + s₀ * w) := hm29k (by omega)
    have hsLt : s₀ < outerNumWords w outerW b := by omega
    have hremPos : 0 < outerW b - s₀ * w := by
      by_contra h0
      have hle : outerW b ≤ s₀ * w := by omega
      have hdiv : outerNumWords w outerW b ≤ s₀ := by
        unfold outerNumWords
        have hlt : outerW b + w - 1 < (s₀ + 1) * w := by
          have : (s₀ + 1) * w = s₀ * w + w := by ring
          omega
        have : (outerW b + w - 1) / w < s₀ + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        omega
      omega
    have hZPtrGe : SBase + 32 ≤ ζBufBase + outerWordOff w outerW b.1 + s₀ := by omega
    have hZPtrLt : ζBufBase + outerWordOff w outerW b.1 + s₀ < ζBufBase + outerWordOff w outerW numOuter := by omega
    have hmZcur : m (ζBufBase + outerWordOff w outerW b.1 + s₀) = sliceWord (ζ b) s₀ := by
      rw [hpresZ _ hZPtrGe hZPtrLt]; exact hmZ ⟨s₀, hsLt⟩
    set rem := outerW b - s₀ * w
    set subLen := min w rem
    let pkt := mkPkt w 5 c a0 a1 a2 a3 (a4 + s₀ * w) subLen (sliceWord (ζ b) s₀)
    have hBodyBoth := phase4EmitT5Body_spec hw (ζWord := sliceWord (ζ b) s₀) hAtT5A hDisj (by omega)
      (by omega) hZPtrGe (by omega) st hh r m hr7m hmBm (by rw [hpres _ (by omega)]; exact hmW) hm18 hm22 (fun _ => hmZcur)
    obtain ⟨kB, rB, hkB, hrB7, dB⟩ := hBodyBoth.2 hremPos
    set m1 : ℕ → BitVec w := fun a =>
      if a = SBase + 30 then BitVec.ofNat w subLen
      else if a = SBase + 31 then sliceWord (ζ b) s₀
      else m a
    have hm1Pkt : ∀ f : Fin 9, m1 (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩ := fun f => by
      fin_cases f <;> simp [m1, pkt, mkPkt, hm23, hm24, hm25, hm26, hm27, hm28, hm29]
    obtain ⟨kEP, rEP, m2, hkEP, hrEP7, hm2_10, hm2_12, hm2_eq, dEP⟩ :=
      emitPkt_step hw hEPSpec (SBase := SBase) (memBound := memBound) (bitPos := bp) (curPkts := curP) hAtEP hDisj (by omega)
        (by have : 10 * w ≤ (k + 1) * (10 * w) := Nat.le_mul_of_pos_left _ (by omega)
            omega) (by omega)
        { st with pc := pcT5 + 51, regs := rB, mem := m1 } rfl hh hrB7
        (by simp [m1, hmBm])
        (by change m1 (memBound + 7) = _; dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), hpres (memBound + 7) (by omega)]; exact hmW)
        (by change m1 (memBound + 18) = _; dsimp only [m1]; rw [if_neg (by omega), if_neg (by omega), hpres (memBound + 18) (by omega)]; exact hmWm1)
        (by simp [m1, hm12]) (by simp [m1, hm10]) pkt hm1Pkt
    have hm2_lt : ∀ a, a < bp → a ≠ SBase + 10 → a ≠ SBase + 12 → m2 a = m1 a := fun a ha h10 h12 => by
      rw [hm2_eq a h10 h12, emitListMem_outside (by omega)]
    obtain ⟨r3, hr3_7, dT5B⟩ := phase4EmitT5B_spec (by omega)
      (rem := rem) (subLen := subLen) (curOff := a4 + s₀ * w) (ζPtr := ζBufBase + outerWordOff w outerW b.1 + s₀)
      hAtT5B (by omega) (Nat.min_le_right _ _) (by omega)
      st hh rEP m2 hrEP7
      (by rw [hm2_lt (SBase + 18) (by omega) (by omega) (by omega)]; simp [m1, hm18])
      (by rw [hm2_lt (SBase + 22) (by omega) (by omega) (by omega)]; simp [m1, hm22])
      (by rw [hm2_lt (SBase + 29) (by omega) (by omega) (by omega)]; simp [m1, hm29])
      (by rw [hm2_lt (SBase + 30) (by omega) (by omega) (by omega)]; simp [m1])
    set m3 : ℕ → BitVec w := fun a =>
      if a = SBase + 18 then BitVec.ofNat w (rem - subLen)
      else if a = SBase + 29 then BitVec.ofNat w (a4 + s₀ * w + subLen)
      else if a = SBase + 22 then BitVec.ofNat w (ζBufBase + outerWordOff w outerW b.1 + s₀ + 1)
      else m2 a
    have hRemNext : rem - subLen = outerW b - (s₀ + 1) * w := by
      have haux : ∀ a s w : ℕ, (a - s * w) - min w (a - s * w) = a - (s + 1) * w := fun a s w => by
        have : (s + 1) * w = s * w + w := by ring
        by_cases hlt : a - s * w < w
        · rw [min_eq_right (le_of_lt hlt)]; omega
        · rw [min_eq_left (by omega : w ≤ a - s * w)]; omega
      exact haux (outerW b) s₀ w
    have hOffNext : 0 < k → a4 + s₀ * w + subLen = a4 + (s₀ + 1) * w := fun hkpos => by
      have haux2 : ∀ a s w k : ℕ, 1 ≤ w → s + (k + 1) = (a + w - 1) / w → 0 < k → w ≤ a - s * w :=
        fun a s w k hw1 hsk' hkp => by
          by_contra hlt
          have hlt2 : a + w - 1 < (s + 2) * w := by
            have : (s + 2) * w = s * w + 2 * w := by ring
            omega
          have : (a + w - 1) / w < s + 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt2)
          omega
      have hge : w ≤ outerW b - s₀ * w := haux2 (outerW b) s₀ w k (by omega) hsk hkpos
      have hsub : min w (outerW b - s₀ * w) = w := min_eq_left hge
      change a4 + s₀ * w + min w (outerW b - s₀ * w) = a4 + (s₀ + 1) * w
      rw [hsub]; ring
    obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF10, hmF12, hmF16, hmF17, hmF20, hmF21, hmF24, hmF_eq, dRem⟩ :=
      ih (s₀ + 1) (curP + 1) (bp + 10 * w) (by omega) (by omega)
        (by have : (k + 1) * (10 * w) = 10 * w + k * (10 * w) := by ring
            omega) (by omega) r3 m3 hr3_7
        (by simp [m3, hm2_10]) (by simp [m3, hm2_12])
        (by simp [m3, hRemNext])
        (by simp [m3, add_assoc])
        (by simp [m3, hm2_lt (SBase + 23) (by omega) (by omega) (by omega), m1, hm23])
        (by simp [m3, hm2_lt (SBase + 24) (by omega) (by omega) (by omega), m1, hm24])
        (by simp [m3, hm2_lt (SBase + 25) (by omega) (by omega) (by omega), m1, hm25])
        (by simp [m3, hm2_lt (SBase + 26) (by omega) (by omega) (by omega), m1, hm26])
        (by simp [m3, hm2_lt (SBase + 27) (by omega) (by omega) (by omega), m1, hm27])
        (by simp [m3, hm2_lt (SBase + 28) (by omega) (by omega) (by omega), m1, hm28])
        (fun hkpos => by simp [m3, hOffNext hkpos])
        (fun a ha => by
          simp [m3, show a ≠ SBase + 18 by omega, show a ≠ SBase + 29 by omega, show a ≠ SBase + 22 by omega,
            hm2_lt a (by omega) (by omega) (by omega), m1, show a ≠ SBase + 30 by omega,
            show a ≠ SBase + 31 by omega, hpres a ha])
        (fun a ha1 ha2 => by
          simp [m3, show a ≠ SBase + 18 by omega, show a ≠ SBase + 29 by omega, show a ≠ SBase + 22 by omega,
            hm2_lt a (by omega) (by omega) (by omega), m1, show a ≠ SBase + 30 by omega,
            show a ≠ SBase + 31 by omega, hpresZ a ha1 ha2])
        (by simp [m3, hm2_lt SBase (by omega) (by omega) (by omega), m1, hmBm])
    have hListEq : (List.ofFn fun i : Fin (k + 1) =>
          let s := s₀ + i.1
          mkPkt w 5 c a0 a1 a2 a3 (a4 + s * w) (min w (outerW b - s * w)) (sliceWord (ζ b) s)) =
        [pkt] ++ (List.ofFn fun i : Fin k =>
          let s := s₀ + 1 + i.1
          mkPkt w 5 c a0 a1 a2 a3 (a4 + s * w) (min w (outerW b - s * w)) (sliceWord (ζ b) s)) := by
      rw [List.ofFn_succ]; simp only [List.singleton_append, pkt, subLen, rem, Fin.val_succ]
      congr 1; congr 1; funext i; congr 1 <;> [ring_nf; (congr 1; congr 1; ring_nf); (congr 1; omega)]
    refine ⟨kB + kEP + 28 + kRem, rF, mF,
      by have : (150 * w + 53) * (k + 1) = (150 * w + 53) * k + (150 * w + 53) := by ring
         omega,
      hrF7, by rw [hmF10]; congr 1; omega,
      by rw [hmF12]; congr 1; ring,
      by rw [hmF16]; simp [m3, hm2_lt (SBase + 16) (by omega) (by omega) (by omega), m1],
      by rw [hmF17]; simp [m3, hm2_lt (SBase + 17) (by omega) (by omega) (by omega), m1],
      by rw [hmF20]; simp [m3, hm2_lt (SBase + 20) (by omega) (by omega) (by omega), m1],
      by rw [hmF21]; simp [m3, hm2_lt (SBase + 21) (by omega) (by omega) (by omega), m1],
      hmF24, ?_, ((dB.trans dEP).trans dT5B).trans dRem⟩
    intro a h10 h12 hnt
    rw [hmF_eq a h10 h12 hnt, hListEq, ← emitListMem_append (by omega)]
    simp only [List.length_singleton, one_mul]
    refine emitListMem_congr ?_
    simp only [m3, show a ≠ SBase + 18 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 29 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 22 by intro h; exact hnt (by simp [isCellTemp, h]), ↓reduceIte]
    rw [hm2_eq a h10 h12]
    refine emitListMem_congr ?_
    simp [m1, show a ≠ SBase + 30 by intro h; exact hnt (by simp [isCellTemp, h]),
      show a ≠ SBase + 31 by intro h; exact hnt (by simp [isCellTemp, h])]

/-- Full Phase 4c (`phase4EmitAttProg`, len `259`): emits Types 4 & 5 packets, increments `c`, jumps to `pc4`. -/
private lemma phase4EmitAtt_spec {w : ℕ} (hw : 4 ≤ w)
    {emitPktProg : ℕ → RAMProgram}
    (hEPLen : ∀ pc, (emitPktProg pc).length = 43)
    (hEPSpec : ∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
      progAt prog pc₀ (emitPktProg pc₀) →
      memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
        st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
        st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
        ∀ (pkt : Fin 10 → BitVec w),
          (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
          ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
            DetExec prog steps st
              { st with
                pc := pc₀ + 43
                regs := regs'
                mem := fun a =>
                  if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                  else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                  else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                    let d := a - bitPos
                    if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                    then BitVec.ofNat w 1 else 0
                  else st.mem a })
    {prog : RAMProgram} {pcEAtt pc4 SBase memBound outerWPtr ζBufBase cp intWBase attBase
        numOuter nI nT c curPkts bitPos : ℕ}
    (outerW : Fin numOuter → ℕ)
    (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
    (intW : Fin nI → ℕ) (att : Fin nT → Fin 7 → ℕ)
    (hAt : progAt prog pcEAtt (phase4EmitAttProg emitPktProg pcEAtt pc4))
    (hDisj : memBound + 19 ≤ SBase)
    (hCpEnd : cp + 4 ≤ memBound) (hIntEnd : intWBase + nI ≤ memBound) (hAttEnd : attBase + 7 * nT ≤ memBound)
    (hOuterEnd : outerWPtr + numOuter ≤ memBound)
    (hZBase : SBase + 32 + numOuter ≤ ζBufBase)
    (hBPGe : ζBufBase + outerWordOff w outerW numOuter ≤ bitPos)
    (hAttValid : ∀ j' : Fin nT,
      att j' 5 ≤ 1 ∧
      (att j' 5 = 0 → att j' 6 < nI) ∧
      (att j' 5 = 1 → att j' 6 < numOuter) ∧
      (∀ f : Fin 7, att j' f < 2 ^ w) ∧
      att j' 4 + (if h : att j' 5 = 1 ∧ att j' 6 < numOuter then outerW ⟨att j' 6, h.2⟩ else 0) < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pcEAtt) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmWm1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hm3 : st.mem (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hm5 : st.mem (SBase + 5) = BitVec.ofNat w ζBufBase)
    (hm10 : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (hm12 : st.mem (SBase + 12) = BitVec.ofNat w bitPos)
    (hm13 : st.mem (SBase + 13) = BitVec.ofNat w c)
    (hm14 : st.mem (SBase + 14) = BitVec.ofNat w cp)
    (hm20 : st.mem (SBase + 20) = BitVec.ofNat w attBase)
    (hm21 : st.mem (SBase + 21) = BitVec.ofNat w intWBase)
    (hm24 : st.mem (SBase + 24) = BitVec.ofNat w c)
    (hmCp3 : st.mem (cp + 3) = BitVec.ofNat w nT)
    (hmInt : ∀ b : Fin nI, st.mem (intWBase + b.1) = BitVec.ofNat w (intW b))
    (hmAtt : ∀ (j' : Fin nT) (f : Fin 7), st.mem (attBase + 7 * j'.1 + f.1) = BitVec.ofNat w (att j' f))
    (hmOW : ∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (hmOff : ∀ b : Fin numOuter, st.mem (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1))
    (hmZ : ∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
      st.mem (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) :
    let L_att : List (Fin 10 → BitVec w) := (List.ofFn fun j' : Fin nT =>
      if att j' 5 = 0 then
        let b := att j' 6
        let iw := if hb : b < nI then intW ⟨b, hb⟩ else 0
        [mkPkt w 4 c (att j' 0) (att j' 1) (att j' 2)
          (att j' 3) (att j' 4) b (BitVec.ofNat w iw)]
      else
        let b := att j' 6
        let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
        let numSub := (aw + w - 1) / w
        List.ofFn fun s : Fin numSub =>
          let subLen := min w (aw - s.1 * w)
          let ζWord : BitVec w := BitVec.ofNat w
            (∑ off : Fin subLen,
              if hb : b < numOuter then
                if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                  if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                else 0
              else 0)
          mkPkt w 5 c (att j' 0) (att j' 1) (att j' 2)
            (att j' 3) (att j' 4 + s.1 * w) subLen ζWord).flatten
    bitPos + L_att.length * (10 * w) < 2 ^ w → curPkts + L_att.length < 2 ^ w →
    ∃ steps r' m',
      steps ≤ (150 * w + 85) * L_att.length + 80 * nT + 40 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + L_att.length) ∧
      m' (SBase + 12) = BitVec.ofNat w (bitPos + L_att.length * (10 * w)) ∧
      m' (SBase + 13) = BitVec.ofNat w (c + 1) ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
        m' a = emitListMem bitPos L_att st.mem a) ∧
      DetExec prog steps st { st with pc := pc4, regs := r', mem := m' } := by
  dsimp only
  intro hBPLt hCurLt
  set pcTLoop := pcEAtt + 13
  set pcT5 := pcTLoop + 113
  set pcDone := pcT5 + 122
  obtain ⟨hAtInit, h⟩ := progAt_peel hAt phase4EmitAttInit_len
  obtain ⟨hAtHead, h⟩ := progAt_peel h (phase4EmitAttHead_len _ _ _)
  obtain ⟨hAtEP4, h⟩ := progAt_peel h (hEPLen _)
  obtain ⟨hAtJ4, h⟩ := progAt_peel h (by rfl : (jmp pcTLoop).length = 3)
  obtain ⟨hAtT5A, h⟩ := progAt_peel h (phase4EmitT5A_len _ _)
  obtain ⟨hAtEP5, h⟩ := progAt_peel h (hEPLen _)
  obtain ⟨hAtT5B, hAtDone⟩ := progAt_peel h (phase4EmitT5B_len _)
  -- Step 1: `phase4EmitAttInit` (`13` steps)
  set m1 : ℕ → BitVec w := fun a =>
    if a = SBase + 16 then BitVec.ofNat w 0
    else if a = SBase + 17 then BitVec.ofNat w nT
    else st.mem a
  obtain ⟨r1, hr1_7, dInit⟩ := phase4EmitAttInit_spec hAtInit (by omega) (by omega) st hpc hh hr7 hm14 hmCp3
  -- Step 2: Outer attachment loop (`pcTLoop → pcDone`)
  let attPkts : Fin nT → List (Fin 10 → BitVec w) := fun j' =>
    if att j' 5 = 0 then
      let b := att j' 6
      let iw := if hb : b < nI then intW ⟨b, hb⟩ else 0
      [mkPkt w 4 c (att j' 0) (att j' 1) (att j' 2)
        (att j' 3) (att j' 4) b (BitVec.ofNat w iw)]
    else
      let b := att j' 6
      let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
      let numSub := (aw + w - 1) / w
      List.ofFn fun s : Fin numSub =>
        let subLen := min w (aw - s.1 * w)
        let ζWord : BitVec w := BitVec.ofNat w
          (∑ off : Fin subLen,
            if hb : b < numOuter then
              if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
              else 0
            else 0)
        mkPkt w 5 c (att j' 0) (att j' 1) (att j' 2)
          (att j' 3) (att j' 4 + s.1 * w) subLen ζWord
  have hAttLoop : ∀ (rem idx curP bp : ℕ) (hidx : idx + rem = nT)
      (hBPge' : ζBufBase + outerWordOff w outerW numOuter ≤ bp)
      (r : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r 7 = BitVec.ofNat w SBase →
      m (SBase + 3) = BitVec.ofNat w outerWPtr →
      m (SBase + 5) = BitVec.ofNat w ζBufBase →
      m (SBase + 10) = BitVec.ofNat w curP →
      m (SBase + 12) = BitVec.ofNat w bp →
      m (SBase + 16) = BitVec.ofNat w idx →
      m (SBase + 17) = BitVec.ofNat w nT →
      m (SBase + 20) = BitVec.ofNat w (attBase + 7 * idx) →
      m (SBase + 21) = BitVec.ofNat w intWBase →
      m (SBase + 24) = BitVec.ofNat w c →
      (∀ a, a < SBase → m a = st.mem a) →
      (∀ a, SBase + 32 ≤ a → a < ζBufBase + outerWordOff w outerW numOuter → m a = st.mem a) →
      m SBase = BitVec.ofNat w memBound →
      let Lrem : List (Fin 10 → BitVec w) := (List.ofFn fun k : Fin rem => attPkts ⟨idx + k.1, by omega⟩).flatten
      bp + Lrem.length * (10 * w) < 2 ^ w → curP + Lrem.length < 2 ^ w →
      ∃ steps r' m',
        steps ≤ (150 * w + 85) * Lrem.length + 80 * rem + 10 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curP + Lrem.length) ∧
        m' (SBase + 12) = BitVec.ofNat w (bp + Lrem.length * (10 * w)) ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m' a = emitListMem bp Lrem m a) ∧
        DetExec prog steps { st with pc := pcTLoop, regs := r, mem := m }
          { st with pc := pcDone, regs := r', mem := m' } := by
    intro rem
    induction rem with
    | zero =>
      intro idx curP bp hidx _ r m hr7m _ _ hm10' hm12' hm16 hm17 _ _ _ _ _ _
      dsimp only; intro _ _
      have hEq : idx = nT := by omega
      obtain ⟨r', hr7', dExit⟩ := phase4EmitAttHead_exit (by omega) hAtHead (by omega) (by omega) st hh r m hr7m
        (by rw [hm16, hEq]) hm17
      refine ⟨10, r', m, by omega, hr7', by simpa using hm10', by simpa using hm12',
        fun a _ _ _ => by simp [emitListMem_nil], dExit⟩
    | succ rem ih =>
      intro idx curP bp hidx hBPge' r m hr7m hm3' hm5' hm10' hm12' hm16 hm17 hm20' hm21' hm24' hpres hpresZ hmBm
      dsimp only; intro hBPLt' hCurLt'
      let jf : Fin nT := ⟨idx, by omega⟩
      let L1 := attPkts jf
      let Ltail : List (Fin 10 → BitVec w) := (List.ofFn fun k : Fin rem => attPkts ⟨idx + 1 + k.1, by omega⟩).flatten
      have hLsplit : (List.ofFn fun k : Fin (rem + 1) => attPkts ⟨idx + k.1, by omega⟩).flatten = L1 ++ Ltail := by
        rw [List.ofFn_succ, List.flatten_cons]
        simp only [Fin.val_succ, L1, Ltail, jf]
        congr 1; congr 1; congr 1; funext k
        have : idx + (k.1 + 1) = idx + 1 + k.1 := by omega
        simp only [this]
      rw [hLsplit, List.length_append] at hBPLt' hCurLt'
      have hV := hAttValid jf
      -- Head load (`47` steps): `pcTLoop → pcTLoop + 50`
      set mA : ℕ → BitVec w := fun a =>
        if a = SBase + 16 then BitVec.ofNat w (idx + 1)
        else if a = SBase + 20 then BitVec.ofNat w (attBase + 7 * idx + 7)
        else if a = SBase + 25 then BitVec.ofNat w (att jf 0)
        else if a = SBase + 26 then BitVec.ofNat w (att jf 1)
        else if a = SBase + 27 then BitVec.ofNat w (att jf 2)
        else if a = SBase + 28 then BitVec.ofNat w (att jf 3)
        else if a = SBase + 29 then BitVec.ofNat w (att jf 4)
        else m a
      obtain ⟨rA, hrA3, hrA4, hrA7, dLoad⟩ :=
        phase4EmitAttHead_load (att jf) hAtHead (by omega) (by omega) (by omega) (by omega) st hh r m hr7m hm16 hm17 hm20'
          (fun f => by rw [hpres _ (by have := f.2; omega)]; exact hmAtt jf f)
      have hmA_lt : ∀ a, a < SBase → mA a = st.mem a := fun a ha => by
        simp [mA, show a ≠ SBase + 16 by omega, show a ≠ SBase + 20 by omega, show a ≠ SBase + 25 by omega,
          show a ≠ SBase + 26 by omega, show a ≠ SBase + 27 by omega, show a ≠ SBase + 28 by omega,
          show a ≠ SBase + 29 by omega, hpres a ha]
      have hmA_Z : ∀ a, SBase + 32 ≤ a → a < ζBufBase + outerWordOff w outerW numOuter → mA a = st.mem a := fun a ha1 ha2 => by
        simp [mA, show a ≠ SBase + 16 by omega, show a ≠ SBase + 20 by omega, show a ≠ SBase + 25 by omega,
          show a ≠ SBase + 26 by omega, show a ≠ SBase + 27 by omega, show a ≠ SBase + 28 by omega,
          show a ≠ SBase + 29 by omega, hpresZ a ha1 ha2]
      have hBranch := phase4EmitAttHead_branch (by omega) (intWBase := intWBase) intW hAtHead (by omega) (by omega) st hh rA mA hrA3 hrA4 hrA7
        (by simp [mA, hm21']) (fun k => by rw [hmA_lt (intWBase + k.1) (by have := k.2; omega)]; exact hmInt k)
      -- One attachment (`pcTLoop + 50 → pcTLoop`)
      have hOne : ∃ k1 r2 m2,
          k1 ≤ (150 * w + 85) * L1.length + 33 ∧
          r2 7 = BitVec.ofNat w SBase ∧
          m2 (SBase + 10) = BitVec.ofNat w (curP + L1.length) ∧
          m2 (SBase + 12) = BitVec.ofNat w (bp + L1.length * (10 * w)) ∧
          m2 (SBase + 16) = BitVec.ofNat w (idx + 1) ∧
          m2 (SBase + 17) = BitVec.ofNat w nT ∧
          m2 (SBase + 20) = BitVec.ofNat w (attBase + 7 * (idx + 1)) ∧
          m2 (SBase + 21) = BitVec.ofNat w intWBase ∧
          m2 (SBase + 24) = BitVec.ofNat w c ∧
          (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m2 a = emitListMem bp L1 mA a) ∧
          DetExec prog k1 { st with pc := pcTLoop + 50, regs := rA, mem := mA }
            { st with pc := pcTLoop, regs := r2, mem := m2 } := by
        by_cases ha5 : att jf 5 = 0
        · have hb : att jf 6 < nI := hV.2.1 ha5
          let pkt4 := mkPkt w 4 c (att jf 0) (att jf 1) (att jf 2) (att jf 3) (att jf 4) (att jf 6) (BitVec.ofNat w (intW ⟨att jf 6, hb⟩))
          have hL1Eq : L1 = [pkt4] := by simp [L1, attPkts, ha5, hb, pkt4]
          obtain ⟨rB, hrB7, dBr⟩ := hBranch.1 ha5 hb
          set m4 : ℕ → BitVec w := fun a =>
            if a = SBase + 23 then BitVec.ofNat w 4
            else if a = SBase + 30 then BitVec.ofNat w (att jf 6)
            else if a = SBase + 31 then BitVec.ofNat w (intW ⟨att jf 6, hb⟩)
            else mA a
          have hm4Pkt : ∀ f : Fin 9, m4 (SBase + 23 + f.1) = pkt4 ⟨f.1, by omega⟩ := fun f => by
            fin_cases f <;> simp [m4, mA, pkt4, mkPkt, hm24']
          obtain ⟨kEP, rEP, m2, hkEP, hrEP7, hm2_10, hm2_12, hm2_eq, dEP⟩ :=
            emitPkt_step hw hEPSpec (SBase := SBase) (memBound := memBound) (bitPos := bp) (curPkts := curP) hAtEP4 hDisj (by omega)
              (by rw [hL1Eq, List.length_singleton] at hBPLt'
                  have : 10 * w ≤ (1 + Ltail.length) * (10 * w) := Nat.le_mul_of_pos_left _ (by omega)
                  omega)
              (by rw [hL1Eq, List.length_singleton] at hCurLt'; omega)
              { st with pc := pcTLoop + 67, regs := rB, mem := m4 } rfl hh hrB7
              (by simp [m4, mA, hmBm])
              (by change m4 (memBound + 7) = _; dsimp only [m4]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hmA_lt (memBound + 7) (by omega)]; exact hmW)
              (by change m4 (memBound + 18) = _; dsimp only [m4]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hmA_lt (memBound + 18) (by omega)]; exact hmWm1)
              (by simp [m4, mA, hm12']) (by simp [m4, mA, hm10']) pkt4 hm4Pkt
          have dJmp := detExec_jmp (by omega) hAtJ4 { st with pc := pcTLoop + 110, regs := rEP, mem := m2 } rfl hh
          have hm2_lt : ∀ a, a < bp → a ≠ SBase + 10 → a ≠ SBase + 12 → m2 a = m4 a := fun a ha h10 h12 => by
            rw [hm2_eq a h10 h12, emitListMem_outside (by omega)]
          refine ⟨17 + kEP + 3, Function.update (Function.update rEP 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1), m2,
            by rw [hL1Eq, List.length_singleton]; omega, by simp [hrEP7],
            by rw [hm2_10, hL1Eq, List.length_singleton],
            by rw [hm2_12, hL1Eq, List.length_singleton, one_mul],
            by rw [hm2_lt (SBase + 16) (by omega) (by omega) (by omega)]; simp [m4, mA],
            by rw [hm2_lt (SBase + 17) (by omega) (by omega) (by omega)]; simp [m4, mA, hm17],
            by rw [hm2_lt (SBase + 20) (by omega) (by omega) (by omega)]; simp [m4, mA, show attBase + 7 * idx + 7 = attBase + 7 * (idx + 1) by omega],
            by rw [hm2_lt (SBase + 21) (by omega) (by omega) (by omega)]; simp [m4, mA, hm21'],
            by rw [hm2_lt (SBase + 24) (by omega) (by omega) (by omega)]; simp [m4, mA, hm24'], ?_,
            (dBr.trans dEP).trans dJmp⟩
          intro a h10 h12 hnt
          rw [hm2_eq a h10 h12, hL1Eq]
          refine emitListMem_congr ?_
          simp [m4, show a ≠ SBase + 23 by intro h; exact hnt (by simp [isCellTemp, h]),
            show a ≠ SBase + 30 by intro h; exact hnt (by simp [isCellTemp, h]),
            show a ≠ SBase + 31 by intro h; exact hnt (by simp [isCellTemp, h])]
        · have ha51 : att jf 5 = 1 := by omega
          have hb : att jf 6 < numOuter := hV.2.2.1 ha51
          let bf : Fin numOuter := ⟨att jf 6, hb⟩
          have hOffB : att jf 4 + outerW bf < 2 ^ w := by
            have := hV.2.2.2.2; simp only [ha51, hb, and_self, ↓reduceDIte] at this; exact this
          have hL1Eq : L1 = List.ofFn fun s : Fin (outerNumWords w outerW bf) =>
              mkPkt w 5 c (att jf 0) (att jf 1) (att jf 2) (att jf 3)
                (att jf 4 + s.1 * w) (min w (outerW bf - s.1 * w)) (sliceWord (ζ bf) s.1) := by
            apply List.ext_getElem
            · simp only [L1, attPkts, ha51, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hb, ↓reduceDIte,
                List.length_ofFn, outerNumWords, bf]
            · intro i h1 h2
              dsimp only [L1, attPkts]
              simp only [ha51, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.getElem_ofFn, sliceWord, bf]
              congr 1
              · simp only [hb, ↓reduceDIte]
              · congr 1
                refine Finset.sum_bij (fun x _ => ⟨x.1, by have hx := x.2; simp only [hb, ↓reduceDIte] at hx; exact hx⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun y _ => ⟨⟨y.1, by simp only [hb, ↓reduceDIte]; exact y.2⟩, Finset.mem_univ _, rfl⟩)
                  (fun x _ => by simp only [hb, ↓reduceDIte])
          have hL1Len : L1.length = outerNumWords w outerW bf := by rw [hL1Eq, List.length_ofFn]
          obtain ⟨rB, hrB4, hrB7, dBr⟩ := hBranch.2 ha51
          obtain ⟨rT, hrT7, dT5I⟩ := phase4EmitT5Init_spec (outerWPtr := outerWPtr) (ζBufBase := ζBufBase) outerW bf hAtT5A (by omega) hZBase (by omega) st hh rB mA hrB4 hrB7
            (by simp [mA, hm3']) (by simp [mA, hm5'])
            (by rw [hmA_lt (outerWPtr + bf.1) (by have := bf.2; omega)]; exact hmOW bf)
            (by rw [hmA_Z (SBase + 32 + bf.1) (by omega) (by have := bf.2; omega)]; exact hmOff bf)
          set mT : ℕ → BitVec w := fun a =>
            if a = SBase + 23 then BitVec.ofNat w 5
            else if a = SBase + 18 then BitVec.ofNat w (outerW bf)
            else if a = SBase + 22 then BitVec.ofNat w (ζBufBase + outerWordOff w outerW bf.1)
            else mA a
          obtain ⟨kL, r2, m2, hkL, hr2_7, hm2_10, hm2_12, hm2_16, hm2_17, hm2_20, hm2_21, hm2_24, hm2_eq, dT5L⟩ :=
            phase4EmitT5Loop_spec hw hEPSpec (c := c) (a0 := att jf 0) (a1 := att jf 1) (a2 := att jf 2) (a3 := att jf 3) (a4 := att jf 4)
              outerW ζ bf hAtT5A hAtEP5 hAtT5B hDisj hZBase hOffB st hh hmW hmWm1 (hmZ bf)
              (outerNumWords w outerW bf) 0 curP bp (by omega) hBPge'
              (by rw [hL1Len] at hBPLt'
                  have : outerNumWords w outerW bf * (10 * w) ≤ (outerNumWords w outerW bf + Ltail.length) * (10 * w) :=
                    Nat.mul_le_mul_right _ (by omega)
                  omega)
              (by rw [hL1Len] at hCurLt'; omega)
              rT mT hrT7 (by simp [mT, mA, hm10']) (by simp [mT, mA, hm12'])
              (by simp [mT]) (by simp [mT]) (by simp [mT])
              (by simp [mT, mA, hm24'])
              (by dsimp only [mT, mA]; simp) (by dsimp only [mT, mA]; simp)
              (by dsimp only [mT, mA]; simp) (by dsimp only [mT, mA]; simp)
              (fun _ => by dsimp only [mT, mA]; simp)
              (fun a ha => by simp [mT, show a ≠ SBase + 23 by omega, show a ≠ SBase + 18 by omega, show a ≠ SBase + 22 by omega, hmA_lt a ha])
              (fun a ha1 ha2 => by simp [mT, show a ≠ SBase + 23 by omega, show a ≠ SBase + 18 by omega, show a ≠ SBase + 22 by omega, hmA_Z a ha1 ha2])
              (by simp [mT, mA, hmBm])
          have hL1Eq' : (List.ofFn fun i : Fin (outerNumWords w outerW bf) =>
                let s := 0 + i.1
                mkPkt w 5 c (att jf 0) (att jf 1) (att jf 2) (att jf 3) (att jf 4 + s * w) (min w (outerW bf - s * w)) (sliceWord (ζ bf) s)) = L1 := by
            rw [hL1Eq]; congr 1; funext i; simp only [zero_add]
          refine ⟨2 + 23 + kL, r2, m2, ?_, hr2_7,
            by rw [hm2_10, hL1Len], by rw [hm2_12, hL1Len],
            by rw [hm2_16]; simp [mT, mA],
            by rw [hm2_17]; simp [mT, mA, hm17],
            by rw [hm2_20]; simp [mT, mA, show attBase + 7 * idx + 7 = attBase + 7 * (idx + 1) by omega],
            by rw [hm2_21]; simp [mT, mA, hm21'], hm2_24, ?_, (dBr.trans dT5I).trans dT5L⟩
          · rw [hL1Len]
            have : (150 * w + 53) * outerNumWords w outerW bf ≤ (150 * w + 85) * outerNumWords w outerW bf :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · intro a h10 h12 hnt
            rw [hm2_eq a h10 h12 hnt, hL1Eq']
            refine emitListMem_congr ?_
            simp [mT, show a ≠ SBase + 23 by intro h; exact hnt (by simp [isCellTemp, h]),
              show a ≠ SBase + 18 by intro h; exact hnt (by simp [isCellTemp, h]),
              show a ≠ SBase + 22 by intro h; exact hnt (by simp [isCellTemp, h])]
      obtain ⟨k1, r2, m2, hk1, hr2_7, hm2_10, hm2_12, hm2_16, hm2_17, hm2_20, hm2_21, hm2_24, hm2_eq, dOne⟩ := hOne
      have hm2_3 : m2 (SBase + 3) = BitVec.ofNat w outerWPtr := by
        rw [hm2_eq (SBase + 3) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]; simp [mA, hm3']
      have hm2_5 : m2 (SBase + 5) = BitVec.ofNat w ζBufBase := by
        rw [hm2_eq (SBase + 5) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]; simp [mA, hm5']
      have hm2_lt : ∀ a, a < SBase → m2 a = st.mem a := fun a ha => by
        rw [hm2_eq a (by omega) (by omega) (by simp [isCellTemp]; omega), emitListMem_outside (by omega)]; exact hmA_lt a ha
      have hm2_Z : ∀ a, SBase + 32 ≤ a → a < ζBufBase + outerWordOff w outerW numOuter → m2 a = st.mem a := fun a ha1 ha2 => by
        rw [hm2_eq a (by omega) (by omega) (by simp [isCellTemp]; omega), emitListMem_outside (by omega)]; exact hmA_Z a ha1 ha2
      have hm2_B : m2 SBase = BitVec.ofNat w memBound := by
        rw [hm2_eq SBase (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]; simp [mA, hmBm]
      have hRemBPLt : bp + L1.length * (10 * w) + Ltail.length * (10 * w) < 2 ^ w := by
        have : (L1.length + Ltail.length) * (10 * w) = L1.length * (10 * w) + Ltail.length * (10 * w) := by ring
        omega
      have hRemCurLt : curP + L1.length + Ltail.length < 2 ^ w := by omega
      obtain ⟨kRem, rF, mF, hkRem, hrF7, hmF10, hmF12, hmF_eq, dRem⟩ :=
        ih (idx + 1) (curP + L1.length) (bp + L1.length * (10 * w)) (by omega) (by omega) r2 m2
          hr2_7 hm2_3 hm2_5 hm2_10 hm2_12 hm2_16 hm2_17 hm2_20 hm2_21 hm2_24 hm2_lt hm2_Z hm2_B
          hRemBPLt hRemCurLt
      change kRem ≤ (150 * w + 85) * Ltail.length + 80 * rem + 10 at hkRem
      change mF (SBase + 10) = BitVec.ofNat w (curP + L1.length + Ltail.length) at hmF10
      change mF (SBase + 12) = BitVec.ofNat w (bp + L1.length * (10 * w) + Ltail.length * (10 * w)) at hmF12
      refine ⟨47 + k1 + kRem, rF, mF, ?_, hrF7,
        by rw [hmF10, hLsplit, List.length_append]; congr 1; omega,
        by rw [hmF12, hLsplit, List.length_append]; congr 1; ring, ?_, (dLoad.trans dOne).trans dRem⟩
      · rw [hLsplit, List.length_append]
        have : (150 * w + 85) * (L1.length + Ltail.length) =
            (150 * w + 85) * L1.length + (150 * w + 85) * Ltail.length := by ring
        omega
      · intro a h10 h12 hnt
        rw [hmF_eq a h10 h12 hnt, hLsplit, ← emitListMem_append (by omega)]
        refine emitListMem_congr ?_
        rw [hm2_eq a h10 h12 hnt]
        refine emitListMem_congr ?_
        simp [mA, show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 20 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 25 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 26 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 27 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 28 by intro h; exact hnt (by simp [isCellTemp, h]),
          show a ≠ SBase + 29 by intro h; exact hnt (by simp [isCellTemp, h])]
  have hL0Eq : (List.ofFn fun k : Fin nT => attPkts ⟨0 + k.1, by omega⟩).flatten =
      (List.ofFn fun j' : Fin nT => attPkts j').flatten := by
    congr 1; congr 1; funext k; simp only [zero_add]
  obtain ⟨kLoop, r2, m2, hkLoop, hr2_7, hm2_10, hm2_12, hm2_eq, dLoop⟩ :=
    hAttLoop nT 0 curPkts bitPos (by omega) hBPGe r1 m1 hr1_7
      (by simp [m1, hm3]) (by simp [m1, hm5]) (by simp [m1, hm10]) (by simp [m1, hm12])
      (by simp [m1]) (by simp [m1]) (by simp [m1, hm20]) (by simp [m1, hm21]) (by simp [m1, hm24])
      (fun a ha => by simp [m1, show a ≠ SBase + 16 by omega, show a ≠ SBase + 17 by omega])
      (fun a ha1 ha2 => by simp [m1, show a ≠ SBase + 16 by omega, show a ≠ SBase + 17 by omega])
      (by simp [m1, hmB]) (by rw [hL0Eq]; exact hBPLt) (by rw [hL0Eq]; exact hCurLt)
  rw [hL0Eq] at hkLoop hm2_10 hm2_12 hm2_eq
  -- Step 3: `phase4CellDone` (`11` steps): `c := c + 1`, jump to `pc4`
  have hm2_13 : m2 (SBase + 13) = BitVec.ofNat w c := by
    rw [hm2_eq (SBase + 13) (by omega) (by omega) (by simp [isCellTemp]), emitListMem_outside (by omega)]; simp [m1, hm13]
  obtain ⟨r3, hr3_7, dDone⟩ := phase4CellDone_spec (by omega) hAtDone (by omega) st hh r2 m2 hr2_7 hm2_13
  change kLoop ≤ (150 * w + 85) * (List.ofFn fun j' : Fin nT => attPkts j').flatten.length + 80 * nT + 10 at hkLoop
  refine ⟨13 + kLoop + 11, r3, Function.update m2 (SBase + 13) (BitVec.ofNat w (c + 1)),
    by change 13 + kLoop + 11 ≤ (150 * w + 85) * (List.ofFn fun j' : Fin nT => attPkts j').flatten.length + 80 * nT + 40; omega,
    hr3_7,
    by rw [Function.update_of_ne (by omega)]; exact hm2_10,
    by rw [Function.update_of_ne (by omega)]; exact hm2_12,
    by simp, ?_, (dInit.trans dLoop).trans dDone⟩
  intro a h10 h12 h13 hnt
  rw [Function.update_of_ne h13, hm2_eq a h10 h12 hnt]
  refine emitListMem_congr ?_
  simp [m1, show a ≠ SBase + 16 by intro h; exact hnt (by simp [isCellTemp, h]),
    show a ≠ SBase + 17 by intro h; exact hnt (by simp [isCellTemp, h])]

end SimpleOmega94.SpeedupRAMP4c

open SimpleOmega94 in
theorem solution :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    let mkPkt : (w : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
      fun w a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
        match f.1 with
        | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
        | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
        | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0
    let isCellTemp : ℕ → ℕ → Prop := fun SBase a =>
      a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)
    let emitListMem : ∀ {w : ℕ}, ℕ → List (Fin 10 → BitVec w) → (ℕ → BitVec w) → (ℕ → BitVec w) :=
      fun {w} bitPos L m a =>
        if _h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
          let d := a - bitPos
          let k := d / (10 * w)
          let rem := d % (10 * w)
          if _h9 : rem < 9 * w then
            if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
            then BitVec.ofNat w 1 else 0
          else m a
        else m a
    let outerNumWords : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → Fin nO → ℕ :=
      fun w {_} outerW b => (outerW b + w - 1) / w
    let outerWordOff : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → ℕ → ℕ :=
      fun w {_} outerW k => ∑ i : Fin _, if i.1 < k then outerNumWords w outerW i else 0
    let sliceWord : ∀ {w aw : ℕ}, (Fin aw → Bool) → ℕ → BitVec w :=
      fun {w aw} v s =>
        let subLen := min w (aw - s * w)
        BitVec.ofNat w (∑ off : Fin subLen,
          if hoff : s * w + off.1 < aw then if v ⟨s * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0)
    ∃ phase4EmitAttProg : (ℕ → RAMProgram) → ℕ → ℕ → RAMProgram,
      (∀ (emitPktProg : ℕ → RAMProgram),
        (∀ pc, (emitPktProg pc).length = 43) →
        ∀ pcEAtt pc4, (phase4EmitAttProg emitPktProg pcEAtt pc4).length = 259) ∧
      (∀ {w : ℕ} (_hw : 4 ≤ w)
        {emitPktProg : ℕ → RAMProgram},
        (∀ pc, (emitPktProg pc).length = 43) →
        (∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
          progAt prog pc₀ (emitPktProg pc₀) →
          memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
            st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
            st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
            ∀ (pkt : Fin 10 → BitVec w),
              (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
              ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
                detExec prog steps st
                  { st with
                    pc := pc₀ + 43
                    regs := regs'
                    mem := fun a =>
                      if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                      else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                      else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                        let d := a - bitPos
                        if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                        then BitVec.ofNat w 1 else 0
                      else st.mem a }) →
        ∀ {prog : RAMProgram} {pcEAtt pc4 SBase memBound outerWPtr ζBufBase cp intWBase attBase
            numOuter nI nT c curPkts bitPos : ℕ}
          (outerW : Fin numOuter → ℕ)
          (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
          (intW : Fin nI → ℕ) (att : Fin nT → Fin 7 → ℕ),
          progAt prog pcEAtt (phase4EmitAttProg emitPktProg pcEAtt pc4) →
          memBound + 19 ≤ SBase →
          cp + 4 ≤ memBound → intWBase + nI ≤ memBound → attBase + 7 * nT ≤ memBound →
          outerWPtr + numOuter ≤ memBound →
          SBase + 32 + numOuter ≤ ζBufBase →
          ζBufBase + outerWordOff w outerW numOuter ≤ bitPos →
          (∀ j' : Fin nT,
            att j' 5 ≤ 1 ∧
            (att j' 5 = 0 → att j' 6 < nI) ∧
            (att j' 5 = 1 → att j' 6 < numOuter) ∧
            (∀ f : Fin 7, att j' f < 2 ^ w) ∧
            att j' 4 + (if h : att j' 5 = 1 ∧ att j' 6 < numOuter then outerW ⟨att j' 6, h.2⟩ else 0) < 2 ^ w) →
          ∀ (st : RAMState w), st.pc = pcEAtt → st.halted = false →
            st.regs 7 = BitVec.ofNat w SBase →
            st.mem SBase = BitVec.ofNat w memBound →
            st.mem (memBound + 7) = BitVec.ofNat w w →
            st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
            st.mem (SBase + 3) = BitVec.ofNat w outerWPtr →
            st.mem (SBase + 5) = BitVec.ofNat w ζBufBase →
            st.mem (SBase + 10) = BitVec.ofNat w curPkts →
            st.mem (SBase + 12) = BitVec.ofNat w bitPos →
            st.mem (SBase + 13) = BitVec.ofNat w c →
            st.mem (SBase + 14) = BitVec.ofNat w cp →
            st.mem (SBase + 20) = BitVec.ofNat w attBase →
            st.mem (SBase + 21) = BitVec.ofNat w intWBase →
            st.mem (SBase + 24) = BitVec.ofNat w c →
            st.mem (cp + 3) = BitVec.ofNat w nT →
            (∀ b : Fin nI, st.mem (intWBase + b.1) = BitVec.ofNat w (intW b)) →
            (∀ (j' : Fin nT) (f : Fin 7), st.mem (attBase + 7 * j'.1 + f.1) = BitVec.ofNat w (att j' f)) →
            (∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) →
            (∀ b : Fin numOuter,
              st.mem (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) →
            (∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
              st.mem (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) →
            let L_att : List (Fin 10 → BitVec w) := (List.ofFn fun j' : Fin nT =>
              if att j' 5 = 0 then
                let b := att j' 6
                let iw := if hb : b < nI then intW ⟨b, hb⟩ else 0
                [mkPkt w 4 c (att j' 0) (att j' 1) (att j' 2)
                  (att j' 3) (att j' 4) b (BitVec.ofNat w iw)]
              else
                let b := att j' 6
                let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
                let numSub := (aw + w - 1) / w
                List.ofFn fun s : Fin numSub =>
                  let subLen := min w (aw - s.1 * w)
                  let ζWord : BitVec w := BitVec.ofNat w
                    (∑ off : Fin subLen,
                      if hb : b < numOuter then
                        if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                          if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                        else 0
                      else 0)
                  mkPkt w 5 c (att j' 0) (att j' 1) (att j' 2)
                    (att j' 3) (att j' 4 + s.1 * w) subLen ζWord).flatten
            bitPos + L_att.length * (10 * w) < 2 ^ w → curPkts + L_att.length < 2 ^ w →
            ∃ steps r' m',
              steps ≤ (150 * w + 85) * L_att.length + 80 * nT + 40 ∧
              r' 7 = BitVec.ofNat w SBase ∧
              m' (SBase + 10) = BitVec.ofNat w (curPkts + L_att.length) ∧
              m' (SBase + 12) = BitVec.ofNat w (bitPos + L_att.length * (10 * w)) ∧
              m' (SBase + 13) = BitVec.ofNat w (c + 1) ∧
              (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
                m' a = emitListMem bitPos L_att st.mem a) ∧
              detExec prog steps st { st with pc := pc4, regs := r', mem := m' }) := by
  refine ⟨SpeedupRAMP4c.phase4EmitAttProg, SpeedupRAMP4c.phase4EmitAttProg_len, ?_⟩
  intro w hw emitPktProg hEPLen hEPSpec prog pcEAtt pc4 SBase memBound outerWPtr ζBufBase cp intWBase attBase
    numOuter nI nT c curPkts bitPos outerW ζ intW att hAt hDisj hCpEnd hIntEnd hAttEnd hOuterEnd hZBase hBPGe
    hAttValid st hpc hh hr7 hmB hmW hmWm1 hm3 hm5 hm10 hm12 hm13 hm14 hm20 hm21 hm24 hmCp3 hmInt hmAtt hmOW hmOff hmZ
  dsimp only
  intro hBPLt hCurLt
  exact SpeedupRAMP4c.phase4EmitAtt_spec hw hEPLen hEPSpec outerW ζ intW att hAt hDisj hCpEnd hIntEnd hAttEnd
    hOuterEnd hZBase hBPGe hAttValid st hpc hh hr7 hmB hmW hmWm1 hm3 hm5 hm10 hm12 hm13 hm14 hm20 hm21 hm24
    hmCp3 hmInt hmAtt hmOW hmOff hmZ hBPLt hCurLt
