-- Prove2me | Definitions.hex_42.hex_3e.Def_KCF_RAM_Core
-- name    : KCF_RAM_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:10:58.242573+00:00
-- url     : https://prove2.me/theorems/423eeab0-3697-4934-a303-268df8f017f9
-- title:
--   Structured RAM code and its compiler
-- statement:
--   A small structured language of RAM code (skip, a single machine instruction, sequencing, a conditional on a register comparison, and a while loop on a register comparison) together with a compiler into the flat instruction list of the CongruencyTU machine.
--
--   A big-step semantics $\mathrm{Exec}_W(c, r, r', t)$ with an explicit step count $t$ and a word-size bound $2^W$ on every register value is defined, and it is proved that the compiled program reaches $r'$ in exactly the predicted number of machine steps. As a consequence, a terminating execution of the compiled main program yields the machine-level facts `RunBounded` and `outputAfter` used in the definition of polynomial-time computation.
--
--   This is the base layer of a verification framework for concrete polynomial-time algorithms on the platform's RAM model.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine

open Classical

/-! # Structured programs for the `CongruencyTU` integer RAM

A small structured language (`skip`, basic instruction, sequencing, `if R[x] ≤ R[y]`, `while R[x] ≤
R[y]`), a compiler to `CongruencyTU.Program`, a big-step semantics that tracks cost, coins and a
register bit-width bound `W`, and the compiler correctness theorem. -/

namespace KColoringFaster.RAM

open CongruencyTU

/-- Basic (straight-line) instructions: everything except jumps, halt and oracle queries. -/
def isBasic : Instr → Bool
  | .jle _ _ _ => false
  | .halt => false
  | .query _ => false
  | _ => true

/-- Structured code. -/
inductive Code where
  | skip
  | op (i : Instr)
  | seq (a b : Code)
  | ite (x y : ℕ) (a b : Code)
  | loop (x y : ℕ) (body : Code)

namespace Code

/-- Number of compiled instructions. -/
def size : Code → ℕ
  | skip => 0
  | op _ => 1
  | seq a b => a.size + b.size
  | ite _ _ a b => a.size + b.size + 2
  | loop _ _ b => b.size + 3

/-- Compile at absolute offset `o`. Unconditional jumps are `jle 0 0 t`. -/
def compile : Code → ℕ → List Instr
  | skip, _ => []
  | op i, _ => [i]
  | seq a b, o => a.compile o ++ b.compile (o + a.size)
  | ite x y a b, o =>
      [Instr.jle x y (o + b.size + 2)] ++ b.compile (o + 1) ++
        [Instr.jle 0 0 (o + a.size + b.size + 2)] ++ a.compile (o + b.size + 2)
  | loop x y body, o =>
      [Instr.jle x y (o + 2), Instr.jle 0 0 (o + body.size + 3)] ++ body.compile (o + 2) ++
        [Instr.jle 0 0 o]

theorem length_compile : ∀ (a : Code) (o : ℕ), (a.compile o).length = a.size
  | skip, _ => rfl
  | op _, _ => rfl
  | seq a b, o => by simp [compile, size, length_compile a, length_compile b]
  | ite _ _ a b, o => by simp [compile, size, length_compile a, length_compile b] <;> omega
  | loop _ _ b, o => by simp [compile, size, length_compile b] <;> omega

end Code

/-- Machine state without program counter (no oracle is ever used). -/
structure MS where
  reg : ℕ → ℤ
  coinsRead : ℕ
  cost : ℕ

/-- Embed into a full machine state at program counter `pc`. -/
def MS.toSt (m : MS) (pc : ℕ) : State := ⟨pc, m.reg, m.coinsRead, m.cost, 0, 0⟩

/-- Pay one unit of cost (a jump). -/
def MS.tick (m : MS) : MS := { m with cost := m.cost + 1 }

/-- Write `v` into register `d` and pay one unit. -/
def MS.set (m : MS) (d : ℕ) (v : ℤ) : MS :=
  { m with reg := Function.update m.reg d v, cost := m.cost + 1 }

/-- Effect of a basic instruction. -/
def opApply (c : ℕ → Bool) : Instr → MS → MS
  | .const d v, m => m.set d v
  | .copy d a, m => m.set d (m.reg a)
  | .add d a b, m => m.set d (m.reg a + m.reg b)
  | .sub d a b, m => m.set d (m.reg a - m.reg b)
  | .mul d a b, m => m.set d (m.reg a * m.reg b)
  | .div d a b, m => m.set d (m.reg a / m.reg b)
  | .mod d a b, m => m.set d (m.reg a % m.reg b)
  | .load d a, m => m.set d (m.reg (m.reg a).toNat)
  | .store a v, m => m.set (m.reg a).toNat (m.reg v)
  | .coin d, m => { m.set d (if c m.coinsRead then 1 else 0) with coinsRead := m.coinsRead + 1 }
  | _, m => m

/-- Every register has bit length at most `W`. -/
def AllBnd (W : ℕ) (r : ℕ → ℤ) : Prop := ∀ j, Nat.size (r j).natAbs ≤ W

/-- Big-step semantics with coin string `c` and width bound `W`. -/
inductive Exec (W : ℕ) (c : ℕ → Bool) : Code → MS → MS → Prop
  | skip (m : MS) : Exec W c .skip m m
  | op (i : Instr) (m : MS) (hi : isBasic i = true)
      (hb : AllBnd W m.reg → AllBnd W (opApply c i m).reg) :
      Exec W c (.op i) m (opApply c i m)
  | seq (a b : Code) (m1 m2 m3 : MS) : Exec W c a m1 m2 → Exec W c b m2 m3 →
      Exec W c (.seq a b) m1 m3
  | iteT (x y : ℕ) (a b : Code) (m m' : MS) : m.reg x ≤ m.reg y → Exec W c a m.tick m' →
      Exec W c (.ite x y a b) m m'
  | iteF (x y : ℕ) (a b : Code) (m m' : MS) : ¬ m.reg x ≤ m.reg y → Exec W c b m.tick m' →
      Exec W c (.ite x y a b) m m'.tick
  | loopT (x y : ℕ) (body : Code) (m m1 m2 : MS) : m.reg x ≤ m.reg y →
      Exec W c body m.tick m1 → Exec W c (.loop x y body) m1.tick m2 →
      Exec W c (.loop x y body) m m2
  | loopF (x y : ℕ) (body : Code) (m : MS) : ¬ m.reg x ≤ m.reg y →
      Exec W c (.loop x y body) m m.tick.tick

/-- The instruction list `L` sits in `P` at position `o`. -/
def At (P : Program) (o : ℕ) (L : List Instr) : Prop :=
  ∀ k, k < L.length → P[o + k]? = L[k]?

theorem At.left {P : Program} {o : ℕ} {L1 L2 : List Instr} (h : At P o (L1 ++ L2)) :
    At P o L1 := by
  intro k hk
  rw [h k (by simp; omega), List.getElem?_append_left hk]

theorem At.right {P : Program} {o : ℕ} {L1 L2 : List Instr} (h : At P o (L1 ++ L2)) :
    At P (o + L1.length) L2 := by
  intro k hk
  rw [Nat.add_assoc, h (L1.length + k) (by simp; omega), List.getElem?_append_right (by omega)]
  simp

theorem At.head {P : Program} {o : ℕ} {i : Instr} {L : List Instr} (h : At P o (i :: L)) :
    P[o]? = some i := by
  simpa using h 0 (by simp)

theorem At.tail {P : Program} {o : ℕ} {i : Instr} {L : List Instr} (h : At P o (i :: L)) :
    At P (o + 1) L := by
  have := At.right (L1 := [i]) (L2 := L) h
  simpa using this

/-- `a`, compiled at offset `o`, sits in `P` at position `o`. -/
def Placed (P : Program) (o : ℕ) (a : Code) : Prop := At P o (a.compile o)

theorem step_toSt_basic (P : Program) (O : Oracle) (c : ℕ → Bool) (m : MS) (pc : ℕ) (i : Instr)
    (hi : isBasic i = true) (hP : P[pc]? = some i) :
    step P O c (m.toSt pc) = (opApply c i m).toSt (pc + 1) := by
  cases i <;> simp_all [step, MS.toSt, opApply, MS.set, State.setNext, isBasic] <;> rfl

theorem step_toSt_jle (P : Program) (O : Oracle) (c : ℕ → Bool) (m : MS) (pc x y t : ℕ)
    (hP : P[pc]? = some (Instr.jle x y t)) :
    step P O c (m.toSt pc) = m.tick.toSt (if m.reg x ≤ m.reg y then t else pc + 1) := by
  simp only [step, hP, MS.toSt, MS.tick]; rfl

theorem iterate_add_apply' {α : Type*} (f : α → α) (m n : ℕ) (x : α) :
    f^[m + n] x = f^[n] (f^[m] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem placed_seq_left {P : Program} {o : ℕ} {a b : Code} (h : Placed P o (.seq a b)) :
    Placed P o a := At.left (L2 := b.compile (o + a.size)) h

theorem placed_seq_right {P : Program} {o : ℕ} {a b : Code} (h : Placed P o (.seq a b)) :
    Placed P (o + a.size) b := by
  have := At.right (L1 := a.compile o) (L2 := b.compile (o + a.size)) h
  rwa [Code.length_compile] at this

theorem ite_split (x y o : ℕ) (a b : Code) : (Code.ite x y a b).compile o =
    Instr.jle x y (o + b.size + 2) :: (b.compile (o + 1) ++
      (Instr.jle 0 0 (o + a.size + b.size + 2) :: a.compile (o + b.size + 2))) := by
  simp [Code.compile]

theorem placed_ite_head {P : Program} {o x y : ℕ} {a b : Code} (h : Placed P o (.ite x y a b)) :
    P[o]? = some (Instr.jle x y (o + b.size + 2)) := by
  unfold Placed at h; rw [ite_split] at h; exact h.head

theorem placed_ite_b {P : Program} {o x y : ℕ} {a b : Code} (h : Placed P o (.ite x y a b)) :
    Placed P (o + 1) b := by
  unfold Placed at h; rw [ite_split] at h; exact h.tail.left

theorem placed_ite_rest {P : Program} {o x y : ℕ} {a b : Code} (h : Placed P o (.ite x y a b)) :
    At P (o + 1 + b.size) (Instr.jle 0 0 (o + a.size + b.size + 2) :: a.compile (o + b.size + 2)) := by
  unfold Placed at h; rw [ite_split] at h
  have := h.tail.right; rwa [Code.length_compile] at this

theorem placed_ite_jmp {P : Program} {o x y : ℕ} {a b : Code} (h : Placed P o (.ite x y a b)) :
    P[o + 1 + b.size]? = some (Instr.jle 0 0 (o + a.size + b.size + 2)) :=
  (placed_ite_rest h).head

theorem placed_ite_a {P : Program} {o x y : ℕ} {a b : Code} (h : Placed P o (.ite x y a b)) :
    Placed P (o + b.size + 2) a := by
  have := (placed_ite_rest h).tail
  unfold Placed; rwa [show o + 1 + b.size + 1 = o + b.size + 2 by omega] at this

theorem loop_split (x y o : ℕ) (body : Code) : (Code.loop x y body).compile o =
    Instr.jle x y (o + 2) :: Instr.jle 0 0 (o + body.size + 3) ::
      (body.compile (o + 2) ++ [Instr.jle 0 0 o]) := by
  simp [Code.compile]

theorem placed_loop_head {P : Program} {o x y : ℕ} {body : Code}
    (h : Placed P o (.loop x y body)) : P[o]? = some (Instr.jle x y (o + 2)) := by
  unfold Placed at h; rw [loop_split] at h; exact h.head

theorem placed_loop_exit {P : Program} {o x y : ℕ} {body : Code}
    (h : Placed P o (.loop x y body)) :
    P[o + 1]? = some (Instr.jle 0 0 (o + body.size + 3)) := by
  unfold Placed at h; rw [loop_split] at h; exact h.tail.head

theorem placed_loop_body {P : Program} {o x y : ℕ} {body : Code}
    (h : Placed P o (.loop x y body)) : Placed P (o + 2) body := by
  unfold Placed at h; rw [loop_split] at h
  have := h.tail.tail.left; unfold Placed; rwa [show o + 1 + 1 = o + 2 by omega] at this

theorem placed_loop_back {P : Program} {o x y : ℕ} {body : Code}
    (h : Placed P o (.loop x y body)) : P[o + 2 + body.size]? = some (Instr.jle 0 0 o) := by
  unfold Placed at h; rw [loop_split] at h
  have := h.tail.tail.right.head
  rwa [Code.length_compile, show o + 1 + 1 = o + 2 by omega] at this

/-- Bit bound for a full state. -/
def StBnd (W : ℕ) (s : State) : Prop := AllBnd W s.reg ∧ s.ansBits = 0

theorem Exec.cost_le {W : ℕ} {c : ℕ → Bool} {a : Code} {m m' : MS} (h : Exec W c a m m') :
    m.cost ≤ m'.cost := by
  induction h with
  | skip => exact le_rfl
  | op i m hi _ =>
    cases i <;> simp_all [opApply, MS.set, isBasic]
  | seq _ _ _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | iteT _ _ _ _ _ _ _ _ ih => simp [MS.tick] at ih; omega
  | iteF _ _ _ _ _ _ _ _ ih => simp [MS.tick] at ih ⊢; omega
  | loopT _ _ _ _ _ _ _ _ _ ih1 ih2 => simp [MS.tick] at ih1 ih2; omega
  | loopF => simp [MS.tick]; omega

theorem it1 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[1 + n] x = f^[n] (f x) := by
  rw [Nat.add_comm]; rfl

theorem itS {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

/-- Compiler correctness: a big-step execution is realized by exactly `m'.cost - m.cost` machine
steps from `pc = o` to `pc = o + size`, and every intermediate state respects the width bound. -/
theorem Exec.run {W : ℕ} {c : ℕ → Bool} {a : Code} {m m' : MS} (h : Exec W c a m m')
    (P : Program) (O : Oracle) (o : ℕ) (hP : Placed P o a) :
    (step P O c)^[m'.cost - m.cost] (m.toSt o) = m'.toSt (o + a.size) ∧
      (AllBnd W m.reg → ∀ j ≤ m'.cost - m.cost, StBnd W ((step P O c)^[j] (m.toSt o))) := by
  induction h generalizing o with
  | skip m =>
    refine ⟨by simp [Code.size], ?_⟩
    intro hb j hj
    obtain rfl : j = 0 := by omega
    exact ⟨hb, rfl⟩
  | op i m hi hb =>
    have hP0 : P[o]? = some i := by simpa [Code.compile] using hP 0 (by simp [Code.compile])
    have hc : (opApply c i m).cost = m.cost + 1 := by
      cases i <;> simp_all [opApply, MS.set, isBasic]
    rw [hc, Nat.add_sub_cancel_left]
    refine ⟨by simp [step_toSt_basic P O c m o i hi hP0, Code.size], ?_⟩
    intro hm j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact ⟨hm, rfl⟩
    · simp only [Function.iterate_one, step_toSt_basic P O c m o i hi hP0]
      exact ⟨hb hm, rfl⟩
  | seq a b m1 m2 m3 h1 h2 ih1 ih2 =>
    have c1 := h1.cost_le
    have c2 := h2.cost_le
    obtain ⟨e1, b1⟩ := ih1 o (placed_seq_left hP)
    obtain ⟨e2, b2⟩ := ih2 (o + a.size) (placed_seq_right hP)
    have hsplit : m3.cost - m1.cost = (m2.cost - m1.cost) + (m3.cost - m2.cost) := by omega
    refine ⟨?_, ?_⟩
    · rw [hsplit, iterate_add_apply', e1, e2]; simp [Code.size, Nat.add_assoc]
    · intro hm j hj
      by_cases hj1 : j ≤ m2.cost - m1.cost
      · exact b1 hm j hj1
      · obtain ⟨k, rfl⟩ : ∃ k, j = (m2.cost - m1.cost) + k := ⟨j - (m2.cost - m1.cost), by omega⟩
        rw [iterate_add_apply', e1]
        have hm2 : AllBnd W m2.reg := by
          have := b1 hm (m2.cost - m1.cost) le_rfl
          rw [e1] at this; exact this.1
        exact b2 hm2 k (by omega)
  | iteT x y a b m m' hxy h ih =>
    have c1 := h.cost_le
    simp only [MS.tick] at c1
    obtain ⟨e1, b1⟩ := ih (o + b.size + 2) (placed_ite_a hP)
    have hs : step P O c (m.toSt o) = m.tick.toSt (o + b.size + 2) := by
      rw [step_toSt_jle P O c m o x y _ (placed_ite_head hP), if_pos hxy]
    have hsplit : m'.cost - m.cost = 1 + (m'.cost - m.tick.cost) := by simp [MS.tick]; omega
    refine ⟨?_, ?_⟩
    · rw [hsplit, it1, hs, e1]
      simp [Code.size]; ring_nf
    · intro hm j hj
      rcases j with _ | j
      · exact ⟨hm, rfl⟩
      · rw [show j + 1 = 1 + j by omega, it1, hs]
        exact b1 hm j (by simp [MS.tick] at *; omega)
  | iteF x y a b m m' hxy h ih =>
    have c1 := h.cost_le
    simp only [MS.tick] at c1
    obtain ⟨e1, b1⟩ := ih (o + 1) (placed_ite_b hP)
    have hs : step P O c (m.toSt o) = m.tick.toSt (o + 1) := by
      rw [step_toSt_jle P O c m o x y _ (placed_ite_head hP), if_neg hxy]
    have hs2 : step P O c (m'.toSt (o + 1 + b.size)) = m'.tick.toSt (o + a.size + b.size + 2) := by
      rw [step_toSt_jle P O c m' _ 0 0 _ (placed_ite_jmp hP), if_pos le_rfl]
    have hsplit : m'.tick.cost - m.cost = (1 + (m'.cost - m.tick.cost)) + 1 := by
      simp [MS.tick]; omega
    have hmb : AllBnd W m.tick.reg → AllBnd W m'.reg := by
      intro hm; have := b1 hm _ le_rfl; rw [e1] at this; exact this.1
    refine ⟨?_, ?_⟩
    · rw [hsplit, itS, it1, hs, e1, hs2]
      simp [Code.size]; ring_nf
    · intro hm j hj
      by_cases hj1 : j ≤ 1 + (m'.cost - m.tick.cost)
      · rcases j with _ | j
        · exact ⟨hm, rfl⟩
        · rw [show j + 1 = 1 + j by omega, it1, hs]
          exact b1 hm j (by omega)
      · have : j = (1 + (m'.cost - m.tick.cost)) + 1 := by simp [MS.tick] at *; omega
        rw [this, itS, it1, hs, e1, hs2]
        exact ⟨hmb hm, rfl⟩
  | loopT x y body m m1 m2 hxy hb hl ihb ihl =>
    have cb := hb.cost_le
    have cl := hl.cost_le
    simp only [MS.tick] at cb cl
    obtain ⟨eb, bb⟩ := ihb (o + 2) (placed_loop_body hP)
    obtain ⟨el, bl⟩ := ihl o hP
    have hs : step P O c (m.toSt o) = m.tick.toSt (o + 2) := by
      rw [step_toSt_jle P O c m o x y _ (placed_loop_head hP), if_pos hxy]
    have hs2 : step P O c (m1.toSt (o + 2 + body.size)) = m1.tick.toSt o := by
      rw [step_toSt_jle P O c m1 _ 0 0 _ (placed_loop_back hP), if_pos le_rfl]
    have hsplit : m2.cost - m.cost =
        ((1 + (m1.cost - m.tick.cost)) + 1) + (m2.cost - m1.tick.cost) := by
      simp [MS.tick]; omega
    have hmb : AllBnd W m.tick.reg → AllBnd W m1.reg := by
      intro hm; have := bb hm _ le_rfl; rw [eb] at this; exact this.1
    have hpre : (step P O c)^[(1 + (m1.cost - m.tick.cost)) + 1] (m.toSt o) = m1.tick.toSt o := by
      rw [itS, it1, hs, eb, hs2]
    refine ⟨?_, ?_⟩
    · rw [hsplit, iterate_add_apply', hpre, el]
    · intro hm j hj
      by_cases hj1 : j ≤ 1 + (m1.cost - m.tick.cost)
      · rcases j with _ | j
        · exact ⟨hm, rfl⟩
        · rw [show j + 1 = 1 + j by omega, it1, hs]
          exact bb hm j (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, j = ((1 + (m1.cost - m.tick.cost)) + 1) + k :=
          ⟨j - ((1 + (m1.cost - m.tick.cost)) + 1), by omega⟩
        rw [iterate_add_apply', hpre]
        exact bl (hmb hm) k (by omega)
  | loopF x y body m hxy =>
    have hs : step P O c (m.toSt o) = m.tick.toSt (o + 1) := by
      rw [step_toSt_jle P O c m o x y _ (placed_loop_head hP), if_neg hxy]
    have hs2 : step P O c (m.tick.toSt (o + 1)) = m.tick.tick.toSt (o + body.size + 3) := by
      rw [step_toSt_jle P O c m.tick _ 0 0 _ (placed_loop_exit hP), if_pos le_rfl]
    have hc : m.tick.tick.cost - m.cost = 0 + 1 + 1 := by simp [MS.tick]; omega
    refine ⟨?_, ?_⟩
    · rw [hc, itS, itS, Function.iterate_zero_apply, hs, hs2]
      simp [Code.size, Nat.add_assoc]
    · intro hm j hj
      rw [hc] at hj
      interval_cases j
      · exact ⟨hm, rfl⟩
      · simp only [Function.iterate_one, hs]; exact ⟨hm, rfl⟩
      · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, itS, itS, Function.iterate_zero_apply, hs, hs2]
        exact ⟨hm, rfl⟩

theorem run_eq_iterate (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (t : ℕ) :
    run P O c I t = (step P O c)^[t] (initState I) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [itS, ← ih]; rfl

theorem step_halted (P : Program) (O : Oracle) (c : ℕ → Bool) (s : State)
    (h : isHalted P s = true) : step P O c s = s := by
  unfold isHalted at h; unfold step
  split <;> simp_all

theorem iterate_halted (P : Program) (O : Oracle) (c : ℕ → Bool) (s : State)
    (h : isHalted P s = true) (k : ℕ) : (step P O c)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [itS, ih, step_halted P O c s h]

/-- The initial machine state on input `I`, without program counter. -/
def initMS (I : List ℤ) : MS := ⟨(initState I).reg, 0, 0⟩

theorem initMS_toSt (I : List ℤ) : (initMS I).toSt 0 = initState I := rfl

theorem size_le_bitSize_of_mem (I : List ℤ) (z : ℤ) (hz : z ∈ I) :
    Nat.size z.natAbs ≤ bitSize I := by
  unfold bitSize
  have : 1 + Nat.size z.natAbs ∈ I.map fun z => 1 + Nat.size z.natAbs := List.mem_map_of_mem hz
  have := List.le_sum_of_mem this
  omega

theorem length_le_bitSize (I : List ℤ) : I.length ≤ bitSize I := by
  unfold bitSize
  induction I with
  | nil => simp
  | cons z I ih => simp; omega

theorem initMS_bnd (I : List ℤ) : AllBnd (bitSize I) (initMS I).reg := by
  intro j
  simp only [initMS, initState]
  split_ifs with hj
  · simp only [Int.natAbs_natCast]
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (length_le_bitSize I) |>.trans' le_rfl
  · by_cases hi : j - 1 < I.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact size_le_bitSize_of_mem I _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; simp

/-- Top-level wrap-up: a big-step execution of `a` from the initial state on `I` gives a bounded
run of the compiled program, and determines its output. -/
theorem exec_top {W : ℕ} {c : ℕ → Bool} {a : Code} {I : List ℤ} {m' : MS}
    (h : Exec W c a (initMS I) m') (O : Oracle) (B : ℕ) (q : Polynomial ℕ) (extra : ℕ)
    (hIW : bitSize I ≤ W) (hW : W ≤ q.eval (bitSize I + extra)) (hB : m'.cost ≤ B) :
    RunBounded (a.compile 0) O c I B q extra ∧
      outputAfter (a.compile 0) O c I B = outputOf (m'.toSt a.size) := by
  have hP : Placed (a.compile 0) 0 a := by intro k _; simp
  obtain ⟨e, bnd⟩ := h.run (a.compile 0) O 0 hP
  simp only [initMS, Nat.sub_zero, Nat.zero_add] at e bnd
  have e' : run (a.compile 0) O c I m'.cost = m'.toSt a.size := by
    rw [run_eq_iterate, ← initMS_toSt]; exact e
  have hhalt : isHalted (a.compile 0) (m'.toSt a.size) = true := by
    simp [isHalted, MS.toSt, Code.length_compile]
  have hfix : ∀ t, m'.cost ≤ t → run (a.compile 0) O c I t = m'.toSt a.size := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = m'.cost + k := ⟨t - m'.cost, by omega⟩
    rw [run_eq_iterate, iterate_add_apply', ← run_eq_iterate, e', iterate_halted _ _ _ _ hhalt]
  have hb0 : AllBnd W (initMS I).reg := fun j => (initMS_bnd I j).trans hIW
  refine ⟨⟨⟨m'.cost, by rw [e']; exact hhalt, by rw [e']; simp [MS.toSt]; exact hB⟩, ?_⟩, ?_⟩
  · intro t j
    have hst : StBnd W (run (a.compile 0) O c I t) := by
      by_cases ht : t ≤ m'.cost
      · rw [run_eq_iterate, ← initMS_toSt]; exact bnd hb0 t ht
      · rw [hfix t (by omega)]
        have := bnd hb0 m'.cost le_rfl
        rwa [e] at this
    rw [hst.2, Nat.add_zero]
    exact (hst.1 j).trans hW
  · unfold outputAfter; rw [hfix B hB]

end KColoringFaster.RAM


