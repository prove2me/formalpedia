-- Prove2me | Definitions.hex_cd.hex_ef.Def_KCF_Sim_C
-- name    : KCF_Sim_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:53:58.620747+00:00
-- url     : https://prove2.me/theorems/cdef9493-1e08-451b-ac14-5b06da8d6253
-- title:
--   Interpreter: one simulated step
-- statement:
--   Each instruction block of the interpreter simulates exactly one step of the simulated program. If the interpreter registers represent a state $s$ of $P$ (program counter in $R_1$, $|P|-1$ in $R_2$, $b$ in $R_3$, and simulated register $j$ at address $b+j$), and the current instruction is not a halt, then running the block of that instruction yields a configuration representing the successor state of $s$, with the same coins consumed, at most $30$ units of cost, and registers $9,\dots,b-1$ unchanged. All value and address bounds are checked against the word width $W$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_79.hex_45.Def_KCF_Sim_B

open Classical

/-! # The interpreter: one simulated step -/

namespace KColoringFaster.RAM
open CongruencyTU

/-- The coin string seen by the simulated program when the interpreter starts at coin `k0`. -/
def cs (c : ℕ → Bool) (k0 : ℕ) : ℕ → Bool := fun i => c (k0 + i)

/-- The interpreter registers `r` represent the simulated state `s`. -/
def SimR (P : Program) (base : ℕ) (s : State) (r : ℕ → ℤ) : Prop :=
  r 1 = s.pc ∧ r 2 = (P.length : ℤ) - 1 ∧ r 3 = base ∧ ∀ j, r (base + j) = s.reg j

/-- The largest number occurring in an instruction. -/
def insMax : Instr → ℕ
  | .const d v => max d v.natAbs
  | .copy d a => max d a
  | .add d a b => max d (max a b)
  | .sub d a b => max d (max a b)
  | .mul d a b => max d (max a b)
  | .div d a b => max d (max a b)
  | .mod d a b => max d (max a b)
  | .jle a b t => max a (max b t)
  | .load d a => max d a
  | .store a v => max a v
  | .coin d => d
  | .query a => a
  | .halt => 0

section step
variable {W : ℕ} (P : Program) (base k0 M : ℕ) (c : ℕ → Bool)

/-- Hypotheses shared by all cases of the one-step simulation. -/
structure StepHyp (s : State) (m : MS) : Prop where
  hR : SimR P base s m.reg
  hco : m.coinsRead = k0 + s.coinsRead
  hb : 16 ≤ base
  hbM : base ≤ M
  hpc : s.pc + 1 ≤ M
  hs : ∀ j, (s.reg j).natAbs ≤ M
  hs' : ∀ j, ((step P noOracle (cs c k0) s).reg j).natAbs ≤ M
  hW : 4 * M + 4 < 2 ^ W

/-- The conclusion of the one-step simulation. -/
def StepOK (a : Code) (s : State) (m : MS) : Prop :=
  ∃ m', Exec W c a m m' ∧ SimR P base (step P noOracle (cs c k0) s) m'.reg ∧
    m'.coinsRead = k0 + (step P noOracle (cs c k0) s).coinsRead ∧ m'.cost ≤ m.cost + 30 ∧
    ∀ j, 9 ≤ j → j < base → m'.reg j = m.reg j

theorem step_bin (mk : ℕ → ℕ → ℕ → Instr) (f : ℤ → ℤ → ℤ)
    (hmk : ∀ d a b r, HT.regOp (mk d a b) r = Function.update r d (f (r a) (r b)))
    (hdet : ∀ d a b, HT.isDet (mk d a b) = true)
    (s : State) (m : MS) (d a b : ℕ)
    (e : step P noOracle (cs c k0) s = s.setNext d (f (s.reg a) (s.reg b)))
    (hiM : max d (max a b) ≤ M) (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BIN (mk 5 5 6) d a b) s m := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  have hfv : (f (s.reg a) (s.reg b)).natAbs ≤ M := by
    have := hs' d; rw [e] at this; simpa [State.setNext] using this
  have ha := hs a; have hb' := hs b
  have hva := hv a; have hvb := hv b
  obtain ⟨m1, e1, r1t, r1o, k1, c1⟩ := RD_ex (W := W) base c a 5 (by norm_num) m h3 hb (by omega)
  have h3' : m1.reg 3 = base := by rw [r1o 3 (by norm_num) (by norm_num)]; exact h3
  obtain ⟨m2, e2, r2t, r2o, k2, c2⟩ := RD_ex (W := W) base c b 6 (by norm_num) m1 h3' hb (by omega)
  have r25 : m2.reg 5 = s.reg a := by rw [r2o 5 (by norm_num) (by norm_num), r1t, hva]
  have r26 : m2.reg 6 = s.reg b := by rw [r2t, r1o _ (by omega) (by omega), hvb]
  have e3 := OP_ex (W := W) c (mk 5 5 6) (hdet 5 5 6) m2 (by
    rw [hmk]; exact StepsOK.val W _ _ _ (by rw [r25, r26]; omega))
  set m3 : MS := ⟨HT.regOp (mk 5 5 6) m2.reg, m2.coinsRead, m2.cost + 1⟩ with hm3
  have r35 : m3.reg 5 = f (s.reg a) (s.reg b) := by simp [hm3, hmk, r25, r26]
  have r3o : ∀ j, j ≠ 5 → m3.reg j = m2.reg j := by
    intro j hj; simp [hm3, hmk, Function.update_of_ne hj]
  have h3'' : m3.reg 3 = base := by
    rw [r3o 3 (by norm_num), r2o 3 (by norm_num) (by norm_num)]; exact h3'
  obtain ⟨m4, e4, r4t, r4o, k4, c4⟩ := WR_ex (W := W) base c d 5 (by norm_num) m3 h3'' hb (by omega)
  have r41 : m4.reg 1 = s.pc := by
    rw [r4o 1 (by norm_num) (by omega), r3o 1 (by norm_num), r2o 1 (by norm_num) (by norm_num),
      r1o 1 (by norm_num) (by norm_num), h1]
  obtain ⟨m5, e5, r5t, r5o, k5, c5⟩ := INC_ex (W := W) c m4 (by rw [r41]; omega) (by omega)
  have hother : ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ base + d → m5.reg j = m.reg j := by
    intro j j1 j4 j5 j6 j7 jd
    rw [r5o j j1 j7, r4o j j4 jd, r3o j j5, r2o j j4 j6, r1o j j4 j5]
  refine ⟨m5, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 e5))),
    ⟨?_, ?_, ?_, fun j => ?_⟩, ?_, ?_, fun j hj1 hj2 => ?_⟩
  · rw [r5t, r41, e]; simp [State.setNext]
  · rw [hother 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), h2]
  · rw [hother 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), h3]
  · rw [e]
    by_cases hjd : j = d
    · subst hjd
      rw [r5o _ (by omega) (by omega), r4t, r35]; simp [State.setNext]
    · rw [hother _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv]
      simp [State.setNext, Function.update_of_ne hjd]
  · rw [c5, c4, show m3.coinsRead = m2.coinsRead from rfl, c2, c1, hco, e]; rfl
  · have : m3.cost = m2.cost + 1 := rfl
    omega
  · exact hother j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Finish a block with the `INC` segment. -/
theorem fin_inc (a : Code) (s : State) (m m4 : MS)
    (hex : ∀ m5, Exec W c (Code.ofList INC) m4 m5 → Exec W c a m m5)
    (h1 : m4.reg 1 = s.pc) (h2 : m4.reg 2 = (P.length : ℤ) - 1) (h3 : m4.reg 3 = base)
    (hv : ∀ j, m4.reg (base + j) = (step P noOracle (cs c k0) s).reg j)
    (hfr : ∀ j, 9 ≤ j → j < base → m4.reg j = m.reg j)
    (hco : m4.coinsRead = k0 + (step P noOracle (cs c k0) s).coinsRead) (hk : m4.cost ≤ m.cost + 28)
    (hpc : (step P noOracle (cs c k0) s).pc = s.pc + 1) (hb : 16 ≤ base) (hW : s.pc + 1 < 2 ^ W) :
    StepOK (W := W) P base k0 c a s m := by
  obtain ⟨m5, e5, r5t, r5o, k5, c5⟩ := INC_ex (W := W) c m4 (by rw [h1]; omega) (by omega)
  refine ⟨m5, hex m5 e5, ⟨?_, ?_, ?_, fun j => ?_⟩, ?_, by omega, fun j hj1 hj2 => ?_⟩
  · rw [r5t, h1, hpc]; push_cast; ring
  · rw [r5o 2 (by norm_num) (by norm_num), h2]
  · rw [r5o 3 (by norm_num) (by norm_num), h3]
  · rw [r5o _ (by omega) (by omega), hv]
  · rw [c5, hco]
  · rw [r5o j (by omega) (by omega), hfr j hj1 hj2]

/-- Write `R5` (or `R6`) to virtual register `d`, then finish. -/
theorem fin_wr (a : Code) (s : State) (m m3 : MS) (t : ℕ) (ht : t = 5 ∨ t = 6) (d : ℕ)
    (hex : ∀ m4 m5, Exec W c (Code.ofList (WR d t)) m3 m4 → Exec W c (Code.ofList INC) m4 m5 →
      Exec W c a m m5)
    (h1 : m3.reg 1 = s.pc) (h2 : m3.reg 2 = (P.length : ℤ) - 1) (h3 : m3.reg 3 = base)
    (hv : ∀ j, j ≠ d → m3.reg (base + j) = s.reg j)
    (hreg : (step P noOracle (cs c k0) s).reg = Function.update s.reg d (m3.reg t))
    (hfr : ∀ j, 9 ≤ j → j < base → m3.reg j = m.reg j)
    (hco : m3.coinsRead = k0 + (step P noOracle (cs c k0) s).coinsRead) (hk : m3.cost ≤ m.cost + 25)
    (hpc : (step P noOracle (cs c k0) s).pc = s.pc + 1) (hb : 16 ≤ base) (hW : s.pc + 1 < 2 ^ W)
    (hdW : base + d < 2 ^ W) :
    StepOK (W := W) P base k0 c a s m := by
  obtain ⟨m4, e4, r4t, r4o, k4, c4⟩ := WR_ex (W := W) base c d t (by omega) m3 h3 hb hdW
  refine fin_inc P base k0 c a s m m4 (fun m5 e5 => hex m4 m5 e4 e5) ?_ ?_ ?_ (fun j => ?_)
    (fun j hj1 hj2 => ?_) (by rw [c4, hco]) (by omega) hpc hb hW
  · rw [r4o 1 (by norm_num) (by omega), h1]
  · rw [r4o 2 (by norm_num) (by omega), h2]
  · rw [r4o 3 (by norm_num) (by omega), h3]
  · rw [hreg]
    by_cases hjd : j = d
    · subst hjd; rw [r4t]; simp
    · rw [r4o _ (by omega) (by omega), hv j hjd, Function.update_of_ne hjd]
  · rw [r4o j (by omega) (by omega), hfr j hj1 hj2]

theorem step_const (s : State) (m : MS) (d : ℕ) (v : ℤ) (hiM : max d v.natAbs ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg = Function.update s.reg d v)
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.const d v)) s m := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  have e1 := OP_ex (W := W) c (.const 5 v) rfl m (StepsOK.val W _ _ _ (by omega))
  set m1 : MS := ⟨HT.regOp (.const 5 v) m.reg, m.coinsRead, m.cost + 1⟩ with hm1
  have r1o : ∀ j, j ≠ 5 → m1.reg j = m.reg j := by
    intro j hj; simp [hm1, HT.regOp, Function.update_of_ne hj]
  refine fin_wr P base k0 c _ s m m1 5 (Or.inl rfl) d (fun m4 m5 e4 e5 => .seq _ _ _ _ _ e1
    (.seq _ _ _ _ _ e4 e5)) (by rw [r1o 1 (by norm_num), h1]) (by rw [r1o 2 (by norm_num), h2])
    (by rw [r1o 3 (by norm_num), h3]) (fun j _ => by rw [r1o _ (by omega), hv]) ?_
    (fun j hj1 hj2 => r1o j (by omega)) (by rw [hco, hco']) (by simp [hm1]) hpc' hb (by omega) (by omega)
  rw [hreg']; simp [hm1, HT.regOp]

theorem step_copy (s : State) (m : MS) (d a : ℕ) (hiM : max d a ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg = Function.update s.reg d (s.reg a))
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.copy d a)) s m := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  obtain ⟨m1, e1, r1t, r1o, k1, c1⟩ := RD_ex (W := W) base c a 5 (by norm_num) m h3 hb (by omega)
  refine fin_wr P base k0 c _ s m m1 5 (Or.inl rfl) d (fun m4 m5 e4 e5 => .seq _ _ _ _ _ e1
    (.seq _ _ _ _ _ e4 e5)) (by rw [r1o 1 (by norm_num) (by norm_num), h1])
    (by rw [r1o 2 (by norm_num) (by norm_num), h2])
    (by rw [r1o 3 (by norm_num) (by norm_num), h3]) (fun j _ => by rw [r1o _ (by omega) (by omega), hv]) ?_
    (fun j hj1 hj2 => r1o j (by omega) (by omega)) (by rw [c1, hco, hco']) (by omega) hpc' hb (by omega)
    (by omega)
  rw [hreg', r1t, hv]

theorem step_query (s : State) (m : MS) (a : ℕ) (hiM : a ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg = Function.update s.reg a 0)
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.query a)) s m := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  have e1 := OP_ex (W := W) c (.const 5 0) rfl m (StepsOK.val W _ _ _ (by omega))
  set m1 : MS := ⟨HT.regOp (.const 5 0) m.reg, m.coinsRead, m.cost + 1⟩ with hm1
  have r1o : ∀ j, j ≠ 5 → m1.reg j = m.reg j := by
    intro j hj; simp [hm1, HT.regOp, Function.update_of_ne hj]
  refine fin_wr P base k0 c _ s m m1 5 (Or.inl rfl) a (fun m4 m5 e4 e5 => .seq _ _ _ _ _ e1
    (.seq _ _ _ _ _ e4 e5)) (by rw [r1o 1 (by norm_num), h1]) (by rw [r1o 2 (by norm_num), h2])
    (by rw [r1o 3 (by norm_num), h3]) (fun j _ => by rw [r1o _ (by omega), hv]) ?_
    (fun j hj1 hj2 => r1o j (by omega)) (by rw [hco, hco']) (by simp [hm1]) hpc' hb (by omega) (by omega)
  rw [hreg']; simp [hm1, HT.regOp]

theorem step_coin (s : State) (m : MS) (d : ℕ) (hiM : d ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg =
      Function.update s.reg d (if c (k0 + s.coinsRead) then 1 else 0))
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead + 1)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.coin d)) s m := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  have e1 := Exec.op (W := W) (c := c) (.coin 5) m rfl (fun hb' => by
    simp only [opApply, MS.set]
    exact allBnd_update hb' _ _ (Nat.size_le.mpr (by split_ifs <;> omega)))
  set m1 := opApply c (.coin 5) m with hm1
  have r15 : m1.reg 5 = if c (k0 + s.coinsRead) then 1 else 0 := by
    simp [hm1, opApply, MS.set, hco]
  have r1o : ∀ j, j ≠ 5 → m1.reg j = m.reg j := by
    intro j hj; simp [hm1, opApply, MS.set, Function.update_of_ne hj]
  refine fin_wr P base k0 c _ s m m1 5 (Or.inl rfl) d (fun m4 m5 e4 e5 => .seq _ _ _ _ _ e1
    (.seq _ _ _ _ _ e4 e5)) (by rw [r1o 1 (by norm_num), h1]) (by rw [r1o 2 (by norm_num), h2])
    (by rw [r1o 3 (by norm_num), h3]) (fun j _ => by rw [r1o _ (by omega), hv]) (by rw [hreg', r15])
    (fun j hj1 hj2 => r1o j (by omega)) (by simp [hm1, opApply, hco, hco']; ring)
    (by simp [hm1, opApply, MS.set]) hpc' hb (by omega) (by omega)

theorem step_jle (s : State) (m : MS) (a b t : ℕ) (hiM : max a (max b t) ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = if s.reg a ≤ s.reg b then t else s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg = s.reg)
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.jle a b t)) s m := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  obtain ⟨m1, e1, r1t, r1o, k1, c1⟩ := RD_ex (W := W) base c a 5 (by norm_num) m h3 hb (by omega)
  have h3' : m1.reg 3 = base := by rw [r1o 3 (by norm_num) (by norm_num)]; exact h3
  obtain ⟨m2, e2, r2t, r2o, k2, c2⟩ := RD_ex (W := W) base c b 6 (by norm_num) m1 h3' hb (by omega)
  have r25 : m2.reg 5 = s.reg a := by rw [r2o 5 (by norm_num) (by norm_num), r1t, hv]
  have r26 : m2.reg 6 = s.reg b := by rw [r2t, r1o _ (by omega) (by omega), hv]
  have hm2 : ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 6 → m2.reg j = m.reg j := fun j j4 j5 j6 => by
    rw [r2o j j4 j6, r1o j j4 j5]
  by_cases hc : s.reg a ≤ s.reg b
  · have e3 := OP_ex (W := W) c (.const 1 t) rfl m2.tick (StepsOK.val W _ _ _ (by omega))
    refine ⟨_, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.iteT 5 6 _ _ _ _ (by rw [r25, r26]; exact hc) e3)),
      ⟨?_, ?_, ?_, fun j => ?_⟩, ?_, ?_, fun j hj1 hj2 => ?_⟩
    · simp [HT.regOp, hpc', if_pos hc]
    · simp only [HT.regOp, MS.tick]; rw [Function.update_of_ne (by norm_num),
        hm2 2 (by norm_num) (by norm_num) (by norm_num), h2]
    · simp only [HT.regOp, MS.tick]; rw [Function.update_of_ne (by norm_num),
        hm2 3 (by norm_num) (by norm_num) (by norm_num), h3]
    · simp only [HT.regOp, MS.tick]; rw [Function.update_of_ne (by omega),
        hm2 _ (by omega) (by omega) (by omega), hv, hreg']
    · simp only [MS.tick]; rw [c2, c1, hco, hco']
    · simp only [MS.tick]; omega
    · simp only [HT.regOp, MS.tick]; rw [Function.update_of_ne (by omega),
        hm2 _ (by omega) (by omega) (by omega)]
  · have r21 : m2.tick.reg 1 = s.pc := by
      simp only [MS.tick]; rw [hm2 1 (by norm_num) (by norm_num) (by norm_num), h1]
    obtain ⟨m3, e3, r3t, r3o, k3, c3⟩ := INC_ex (W := W) c m2.tick (by rw [r21]; omega) (by omega)
    refine ⟨_, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.iteF 5 6 _ _ _ _ (by rw [r25, r26]; exact hc) e3)),
      ⟨?_, ?_, ?_, fun j => ?_⟩, ?_, ?_, fun j hj1 hj2 => ?_⟩
    · simp only [MS.tick]; rw [r3t, r21, hpc', if_neg hc]; push_cast; ring
    · simp only [MS.tick]; rw [r3o 2 (by norm_num) (by norm_num)]; simp only [MS.tick]
      rw [hm2 2 (by norm_num) (by norm_num) (by norm_num), h2]
    · simp only [MS.tick]; rw [r3o 3 (by norm_num) (by norm_num)]; simp only [MS.tick]
      rw [hm2 3 (by norm_num) (by norm_num) (by norm_num), h3]
    · simp only [MS.tick]; rw [r3o _ (by omega) (by omega)]; simp only [MS.tick]
      rw [hm2 _ (by omega) (by omega) (by omega), hv, hreg']
    · simp only [MS.tick]; rw [c3]; simp only [MS.tick]; rw [c2, c1, hco, hco']
    · simp only [MS.tick] at k3 ⊢; omega
    · simp only [MS.tick]; rw [r3o _ (by omega) (by omega)]; simp only [MS.tick]
      rw [hm2 _ (by omega) (by omega) (by omega)]

/-- Read `V[a]`, clamp at zero and add `base`: the address of virtual register `(V[a]).toNat`. -/
theorem addr_seg (s : State) (m : MS) (a : ℕ) (hiM : a ≤ M) (H : StepHyp (W := W) P base k0 M c s m) :
    ∃ m3, (∀ (rest : Code) m', Exec W c rest m3 m' →
        Exec W c (.seq (Code.ofList (RD a 5)) (.seq (TONAT 5) (.seq (.op (.add 5 3 5)) rest))) m m') ∧
      m3.reg 5 = ((base + (s.reg a).toNat : ℕ) : ℤ) ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 7 → m3.reg j = m.reg j) ∧ m3.cost ≤ m.cost + 7 ∧
      m3.coinsRead = m.coinsRead := by
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  obtain ⟨m1, e1, r1t, r1o, k1, c1⟩ := RD_ex (W := W) base c a 5 (by norm_num) m h3 hb (by omega)
  obtain ⟨m2, e2, r2t, r2o, k2, c2⟩ := TONAT_ex (W := W) c 5 (by norm_num) m1 (by omega)
  have r25 : m2.reg 5 = ((s.reg a).toNat : ℤ) := by rw [r2t, r1t, hv]
  have r23 : m2.reg 3 = base := by
    rw [r2o 3 (by norm_num) (by norm_num), r1o 3 (by norm_num) (by norm_num), h3]
  have hsa := hs a
  have e3 := OP_ex (W := W) c (.add 5 3 5) rfl m2 (StepsOK.val W _ _ _ (by rw [r23, r25]; omega))
  refine ⟨_, fun rest m' er => .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 er)), ?_,
    fun j j4 j5 j7 => ?_, ?_, ?_⟩
  · simp only [HT.regOp, Function.update_self]; rw [r23, r25]; push_cast; ring
  · simp only [HT.regOp]; rw [Function.update_of_ne j5, r2o j j7 j5, r1o j j4 j5]
  · simp only; omega
  · simp only; rw [c2, c1]

theorem step_load (s : State) (m : MS) (d a : ℕ) (hiM : max d a ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg = Function.update s.reg d (s.reg (s.reg a).toNat))
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.load d a)) s m := by
  obtain ⟨m3, hcont, r35, r3o, k3, c3⟩ := addr_seg P base k0 M c s m a (by omega) H
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  have e4 := OP_ex (W := W) c (.load 6 5) rfl m3 (StepsOK.auto W _ _ (Or.inr (Or.inl ⟨6, 5, rfl⟩)))
  set m4 : MS := ⟨HT.regOp (.load 6 5) m3.reg, m3.coinsRead, m3.cost + 1⟩ with hm4
  have r46 : m4.reg 6 = s.reg (s.reg a).toNat := by
    simp only [hm4, HT.regOp, Function.update_self]
    rw [r35, Int.toNat_natCast, r3o _ (by omega) (by omega) (by omega), hv]
  have r4o : ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 7 → m4.reg j = m.reg j := by
    intro j j4 j5 j6 j7; simp only [hm4, HT.regOp]; rw [Function.update_of_ne j6, r3o j j4 j5 j7]
  refine fin_wr P base k0 c _ s m m4 6 (Or.inr rfl) d (fun m5 m6 e5 e6 =>
    hcont _ _ (.seq _ _ _ _ _ e4 (.seq _ _ _ _ _ e5 e6)))
    (by rw [r4o 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1])
    (by rw [r4o 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h2])
    (by rw [r4o 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h3])
    (fun j _ => by rw [r4o _ (by omega) (by omega) (by omega) (by omega), hv])
    (by rw [hreg', r46]) (fun j hj1 hj2 => r4o j (by omega) (by omega) (by omega) (by omega))
    (by simp only [hm4]; rw [c3, hco, hco']) (by simp only [hm4]; omega) hpc' hb (by omega) (by omega)

theorem step_store (s : State) (m : MS) (a v : ℕ) (hiM : max a v ≤ M)
    (hpc' : (step P noOracle (cs c k0) s).pc = s.pc + 1)
    (hreg' : (step P noOracle (cs c k0) s).reg = Function.update s.reg (s.reg a).toNat (s.reg v))
    (hco' : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead)
    (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length (.store a v)) s m := by
  obtain ⟨m3, hcont, r35, r3o, k3, c3⟩ := addr_seg P base k0 M c s m a (by omega) H
  obtain ⟨⟨h1, h2, h3, hv⟩, hco, hb, hbM, hpc, hs, hs', hW⟩ := H
  have h3' : m3.reg 3 = base := by rw [r3o 3 (by norm_num) (by norm_num) (by norm_num), h3]
  obtain ⟨m4, e4, r4t, r4o, k4, c4⟩ := RD_ex (W := W) base c v 6 (by norm_num) m3 h3' hb (by omega)
  have r46 : m4.reg 6 = s.reg v := by rw [r4t, r3o _ (by omega) (by omega) (by omega), hv]
  have r45 : m4.reg 5 = ((base + (s.reg a).toNat : ℕ) : ℤ) := by
    rw [r4o 5 (by norm_num) (by norm_num), r35]
  have e5 := OP_ex (W := W) c (.store 5 6) rfl m4 (StepsOK.auto W _ _ (Or.inr (Or.inr (Or.inl ⟨5, 6, rfl⟩))))
  set m5 : MS := ⟨HT.regOp (.store 5 6) m4.reg, m4.coinsRead, m4.cost + 1⟩ with hm5
  have r5a : m5.reg (base + (s.reg a).toNat) = s.reg v := by
    simp only [hm5, HT.regOp]; rw [r45, Int.toNat_natCast, Function.update_self, r46]
  have r5o : ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ base + (s.reg a).toNat → m5.reg j = m.reg j := by
    intro j j4 j5 j6 j7 ja; simp only [hm5, HT.regOp]
    rw [r45, Int.toNat_natCast, Function.update_of_ne ja, r4o j j4 j6, r3o j j4 j5 j7]
  refine fin_inc P base k0 c _ s m m5 (fun m6 e6 => hcont _ _ (.seq _ _ _ _ _ e4 (.seq _ _ _ _ _ e5 e6)))
    (by rw [r5o 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), h1])
    (by rw [r5o 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), h2])
    (by rw [r5o 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega), h3])
    (fun j => ?_) (fun j hj1 hj2 => r5o j (by omega) (by omega) (by omega) (by omega) (by omega))
    (by simp only [hm5]; rw [c4, c3, hco, hco']) (by simp only [hm5]; omega) hpc' hb (by omega)
  rw [hreg']
  by_cases hj : j = (s.reg a).toNat
  · subst hj; rw [r5a, Function.update_self]
  · rw [r5o _ (by omega) (by omega) (by omega) (by omega) (by omega), hv, Function.update_of_ne hj]

theorem writeBlock_nil (r : ℕ → ℤ) (a : ℕ) : writeBlock r a [] = Function.update r a 0 := by
  funext j; unfold writeBlock; by_cases h : j = a
  · subst h; simp
  · simp [h]

/-- One simulated step of a non-halting instruction. -/
theorem BLK_step (s : State) (m : MS) (ins : Instr) (hins : P[s.pc]? = some ins) (hh : ins ≠ .halt)
    (hiM : insMax ins ≤ M) (H : StepHyp (W := W) P base k0 M c s m) :
    StepOK (W := W) P base k0 c (BLK P.length ins) s m := by
  cases ins with
  | const d v =>
    have e : step P noOracle (cs c k0) s = s.setNext d v := by unfold step; rw [hins]
    exact step_const P base k0 M c s m d v hiM (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl) H
  | copy d a =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg a) := by unfold step; rw [hins]
    exact step_copy P base k0 M c s m d a hiM (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl) H
  | add d a b =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg a + s.reg b) := by unfold step; rw [hins]
    exact step_bin P base k0 M c Instr.add (· + ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) s m d a b e hiM H
  | sub d a b =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg a - s.reg b) := by unfold step; rw [hins]
    exact step_bin P base k0 M c Instr.sub (· - ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) s m d a b e hiM H
  | mul d a b =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg a * s.reg b) := by unfold step; rw [hins]
    exact step_bin P base k0 M c Instr.mul (· * ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) s m d a b e hiM H
  | div d a b =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg a / s.reg b) := by unfold step; rw [hins]
    exact step_bin P base k0 M c Instr.div (· / ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) s m d a b e hiM H
  | mod d a b =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg a % s.reg b) := by unfold step; rw [hins]
    exact step_bin P base k0 M c Instr.mod (· % ·) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) s m d a b e hiM H
  | jle a b t =>
    have e : step P noOracle (cs c k0) s =
        { s with pc := if s.reg a ≤ s.reg b then t else s.pc + 1, cost := s.cost + 1 } := by
      unfold step; rw [hins]
    exact step_jle P base k0 M c s m a b t hiM (by rw [e]) (by rw [e]) (by rw [e]) H
  | load d a =>
    have e : step P noOracle (cs c k0) s = s.setNext d (s.reg (s.reg a).toNat) := by unfold step; rw [hins]
    exact step_load P base k0 M c s m d a hiM (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl) H
  | store a v =>
    have e : step P noOracle (cs c k0) s = s.setNext (s.reg a).toNat (s.reg v) := by unfold step; rw [hins]
    exact step_store P base k0 M c s m a v hiM (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl) H
  | coin d =>
    have e : step P noOracle (cs c k0) s =
        { s.setNext d (if cs c k0 s.coinsRead then 1 else 0) with coinsRead := s.coinsRead + 1 } := by
      unfold step; rw [hins]
    exact step_coin P base k0 M c s m d hiM (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]) H
  | query a =>
    have q1 : (step P noOracle (cs c k0) s).pc = s.pc + 1 := by unfold step; rw [hins]
    have q2 : (step P noOracle (cs c k0) s).reg = writeBlock s.reg a [] := by unfold step; rw [hins]; rfl
    have q3 : (step P noOracle (cs c k0) s).coinsRead = s.coinsRead := by unfold step; rw [hins]
    exact step_query P base k0 M c s m a hiM q1 (by rw [q2, writeBlock_nil]) q3 H
  | halt => exact absurd rfl hh

end step

end KColoringFaster.RAM


