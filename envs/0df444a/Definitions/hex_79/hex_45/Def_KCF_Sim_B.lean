-- Prove2me | Definitions.hex_79.hex_45.Def_KCF_Sim_B
-- name    : KCF_Sim_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:30:02.257413+00:00
-- url     : https://prove2.me/theorems/7945fd8b-ae8b-531d-909e-982025519c9e
-- title:
--   An interpreter for RAM programs: instruction blocks and dispatch
-- statement:
--   To run an arbitrary RAM program $P$ as a subroutine, the interpreter keeps the simulated registers of $P$ in a memory region starting at an address $b$ (simulated register $j$ lives at address $b+j$) and the simulated program counter in register $R_1$.
--
--   This file defines, for every instruction of $P$, a short block of code that performs the same operation on the simulated registers (reading operands through $b$, writing the result back, and advancing the simulated program counter), the dispatch chain that selects the block of the current instruction, and the interpreter loop, which repeats the dispatch while $$R_1 \le |P|-1.$$
--
--   It also proves the basic execution facts for the read, write and increment segments.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_93.hex_b0.Def_KCF_Sim_A
import Definitions.hex_14.hex_48.Def_KCF_RAM_Prologue

open Classical

/-! # An interpreter for arbitrary RAM programs: code and straight-line segments

The interpreter keeps the simulated program's register `j` at address `base + j` (`R3 = base`),
its program counter in `R1`, `|P| - 1` in `R2`, and uses `R4, …, R8` as scratch. -/

namespace KColoringFaster.RAM
open CongruencyTU

/-- `R t := V[a]` (virtual register `a`). -/
def RD (a t : ℕ) : List Instr := [.const 4 a, .add 4 3 4, .load t 4]

/-- `V[d] := R t`. -/
def WR (d t : ℕ) : List Instr := [.const 4 d, .add 4 3 4, .store 4 t]

/-- `R1 := R1 + 1`. -/
def INC : List Instr := [.const 7 1, .add 1 1 7]

/-- `R t := max (R t) 0`. -/
def TONAT (t : ℕ) : Code := .seq (.op (.const 7 0)) (.ite t 7 (.op (.const t 0)) .skip)

/-- Binary operation block. -/
def BIN (i : Instr) (d a b : ℕ) : Code :=
  .seq (Code.ofList (RD a 5)) (.seq (Code.ofList (RD b 6)) (.seq (.op i)
    (.seq (Code.ofList (WR d 5)) (Code.ofList INC))))

/-- The block simulating one instruction; `N = |P|`. -/
def BLK (N : ℕ) : Instr → Code
  | .const d v => .seq (.op (.const 5 v)) (.seq (Code.ofList (WR d 5)) (Code.ofList INC))
  | .copy d a => .seq (Code.ofList (RD a 5)) (.seq (Code.ofList (WR d 5)) (Code.ofList INC))
  | .add d a b => BIN (.add 5 5 6) d a b
  | .sub d a b => BIN (.sub 5 5 6) d a b
  | .mul d a b => BIN (.mul 5 5 6) d a b
  | .div d a b => BIN (.div 5 5 6) d a b
  | .mod d a b => BIN (.mod 5 5 6) d a b
  | .jle a b t => .seq (Code.ofList (RD a 5)) (.seq (Code.ofList (RD b 6))
      (.ite 5 6 (.op (.const 1 t)) (Code.ofList INC)))
  | .load d a => .seq (Code.ofList (RD a 5)) (.seq (TONAT 5) (.seq (.op (.add 5 3 5))
      (.seq (.op (.load 6 5)) (.seq (Code.ofList (WR d 6)) (Code.ofList INC)))))
  | .store a v => .seq (Code.ofList (RD a 5)) (.seq (TONAT 5) (.seq (.op (.add 5 3 5))
      (.seq (Code.ofList (RD v 6)) (.seq (.op (.store 5 6)) (Code.ofList INC)))))
  | .coin d => .seq (.op (.coin 5)) (.seq (Code.ofList (WR d 5)) (Code.ofList INC))
  | .query a => .seq (.op (.const 5 0)) (.seq (Code.ofList (WR a 5)) (Code.ofList INC))
  | .halt => .op (.const 1 N)

/-- Dispatch on `R1` among the instructions `L = P.drop i`. -/
def DISP (N : ℕ) : List Instr → ℕ → Code
  | [], _ => .skip
  | ins :: L, i => .seq (.op (.const 8 i)) (.ite 1 8 (BLK N ins) (DISP N L (i + 1)))

/-- The interpreter loop: run while `R1 ≤ R2 = |P| - 1`. -/
def SIM (P : Program) : Code := .loop 1 2 (DISP P.length P 0)

theorem tn (x y : ℕ) : ((x : ℤ) + (y : ℤ)).toNat = x + y := by omega

section seg
variable {W : ℕ} (base : ℕ)

theorem RD_ht (a t : ℕ) (ht : 5 ≤ t) (r0 : ℕ → ℤ) (h3 : r0 3 = base) (hb : 16 ≤ base)
    (hW : base + a < 2 ^ W) :
    HT W (Code.ofList (RD a t)) (fun r => r = r0)
      (fun r => r t = r0 (base + a) ∧ ∀ j, j ≠ 4 → j ≠ t → r j = r0 j) 3 := by
  refine (HT.ops W _ r0 (by simp [RD, HT.isDet, isBasic]) ?_).post ?_
  · simp only [RD, stepsOK_cons, stepsOK_nil, and_true]
    refine ⟨StepsOK.val W _ _ _ (by simp; omega), StepsOK.val W _ _ _ ?_, StepsOK.auto W _ _ (by simp)⟩
    simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h3]
    rw [show ((base : ℤ) + (a : ℤ)) = ((base + a : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    exact hW
  · rintro r rfl
    refine ⟨?_, fun j hj4 hjt => ?_⟩
    · simp (disch := omega) only [RD, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h3, tn]
    · simp (disch := omega) only [RD, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h3, tn]

theorem WR_ht (d t : ℕ) (ht : 5 ≤ t) (r0 : ℕ → ℤ) (h3 : r0 3 = base) (hb : 16 ≤ base)
    (hW : base + d < 2 ^ W) :
    HT W (Code.ofList (WR d t)) (fun r => r = r0)
      (fun r => r (base + d) = r0 t ∧ ∀ j, j ≠ 4 → j ≠ base + d → r j = r0 j) 3 := by
  refine (HT.ops W _ r0 (by simp [WR, HT.isDet, isBasic]) ?_).post ?_
  · simp only [WR, stepsOK_cons, stepsOK_nil, and_true]
    refine ⟨StepsOK.val W _ _ _ (by simp; omega), StepsOK.val W _ _ _ ?_, StepsOK.auto W _ _ (by simp)⟩
    simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h3]
    rw [show ((base : ℤ) + (d : ℤ)) = ((base + d : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    exact hW
  · rintro r rfl
    refine ⟨?_, fun j hj4 hjt => ?_⟩
    · simp (disch := omega) only [WR, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h3, tn]
    · simp (disch := omega) only [WR, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h3, tn]

theorem INC_ht (r0 : ℕ → ℤ) (hW : (r0 1 + 1).natAbs < 2 ^ W) (h1W : 1 < 2 ^ W) :
    HT W (Code.ofList INC) (fun r => r = r0)
      (fun r => r 1 = r0 1 + 1 ∧ ∀ j, j ≠ 1 → j ≠ 7 → r j = r0 j) 2 := by
  refine (HT.ops W _ r0 (by simp [INC, HT.isDet, isBasic]) ?_).post ?_
  · simp only [INC, stepsOK_cons, stepsOK_nil, and_true]
    refine ⟨StepsOK.val W _ _ _ (by omega), StepsOK.val W _ _ _ ?_⟩
    simp (disch := omega) only [HT.regOp, upd_ne, upd_eq]; exact hW
  · rintro r rfl
    refine ⟨?_, fun j hj1 hj7 => ?_⟩
    · simp (disch := omega) only [INC, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
    · simp (disch := omega) only [INC, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]

end seg

section ex
variable {W : ℕ} (base : ℕ) (c : ℕ → Bool)

theorem RD_ex (a t : ℕ) (ht : 5 ≤ t) (m : MS) (h3 : m.reg 3 = base) (hb : 16 ≤ base)
    (hW : base + a < 2 ^ W) :
    ∃ m', Exec W c (Code.ofList (RD a t)) m m' ∧ m'.reg t = m.reg (base + a) ∧
      (∀ j, j ≠ 4 → j ≠ t → m'.reg j = m.reg j) ∧ m'.cost ≤ m.cost + 3 ∧ m'.coinsRead = m.coinsRead :=
  by obtain ⟨m', e, ⟨q1, q2⟩, q3, q4⟩ := RD_ht base a t ht m.reg h3 hb hW c m rfl; exact ⟨m', e, q1, q2, q3, q4⟩

theorem WR_ex (d t : ℕ) (ht : 5 ≤ t) (m : MS) (h3 : m.reg 3 = base) (hb : 16 ≤ base)
    (hW : base + d < 2 ^ W) :
    ∃ m', Exec W c (Code.ofList (WR d t)) m m' ∧ m'.reg (base + d) = m.reg t ∧
      (∀ j, j ≠ 4 → j ≠ base + d → m'.reg j = m.reg j) ∧ m'.cost ≤ m.cost + 3 ∧
      m'.coinsRead = m.coinsRead :=
  by obtain ⟨m', e, ⟨q1, q2⟩, q3, q4⟩ := WR_ht base d t ht m.reg h3 hb hW c m rfl; exact ⟨m', e, q1, q2, q3, q4⟩

theorem INC_ex (m : MS) (hW : (m.reg 1 + 1).natAbs < 2 ^ W) (h1W : 1 < 2 ^ W) :
    ∃ m', Exec W c (Code.ofList INC) m m' ∧ m'.reg 1 = m.reg 1 + 1 ∧
      (∀ j, j ≠ 1 → j ≠ 7 → m'.reg j = m.reg j) ∧ m'.cost ≤ m.cost + 2 ∧ m'.coinsRead = m.coinsRead :=
  by obtain ⟨m', e, ⟨q1, q2⟩, q3, q4⟩ := INC_ht m.reg hW h1W c m rfl; exact ⟨m', e, q1, q2, q3, q4⟩

theorem OP_ex (i : Instr) (hi : HT.isDet i = true) (m : MS)
    (hb : AllBnd W m.reg → AllBnd W (HT.regOp i m.reg)) :
    Exec W c (.op i) m ⟨HT.regOp i m.reg, m.coinsRead, m.cost + 1⟩ := by
  have hbas : isBasic i = true := by cases i <;> simp_all [HT.isDet, isBasic]
  have := Exec.op (W := W) (c := c) i m hbas (by rw [HT.opApply_det c i hi]; exact hb)
  rwa [HT.opApply_det c i hi] at this

theorem TONAT_ex (t : ℕ) (ht : t ≠ 7) (m : MS) (h1W : 1 < 2 ^ W) :
    ∃ m', Exec W c (TONAT t) m m' ∧ m'.reg t = ((m.reg t).toNat : ℤ) ∧
      (∀ j, j ≠ 7 → j ≠ t → m'.reg j = m.reg j) ∧ m'.cost ≤ m.cost + 3 ∧ m'.coinsRead = m.coinsRead := by
  have e1 := OP_ex c (.const 7 0) rfl m (StepsOK.val W _ _ _ (by omega))
  set m1 : MS := ⟨HT.regOp (.const 7 0) m.reg, m.coinsRead, m.cost + 1⟩ with hm1
  have h17 : m1.reg 7 = 0 := by simp [hm1, HT.regOp]
  have h1t : m1.reg t = m.reg t := by simp [hm1, HT.regOp, Function.update_of_ne ht]
  by_cases hc : m1.reg t ≤ m1.reg 7
  · have e2 := OP_ex c (.const t 0) rfl m1.tick (StepsOK.val W _ _ _ (by omega))
    refine ⟨_, .seq _ _ _ _ _ e1 (.iteT t 7 _ _ _ _ hc e2), ?_, fun j hj7 hjt => ?_, ?_, rfl⟩
    · simp only [HT.regOp, Function.update_self]
      rw [h1t, h17] at hc; omega
    · simp [HT.regOp, MS.tick, hm1, Function.update_of_ne hjt, Function.update_of_ne hj7]
    · simp [MS.tick, hm1]
  · refine ⟨_, .seq _ _ _ _ _ e1 (.iteF t 7 _ _ _ _ hc (.skip _)), ?_, fun j hj7 hjt => ?_, ?_, rfl⟩
    · simp only [MS.tick]; rw [h1t]; rw [h1t, h17] at hc; omega
    · simp [HT.regOp, MS.tick, hm1, Function.update_of_ne hj7]
    · simp [MS.tick, hm1]

end ex

end KColoringFaster.RAM


