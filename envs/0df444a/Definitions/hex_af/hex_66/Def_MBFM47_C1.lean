-- Prove2me | Definitions.hex_af.hex_66.Def_MBFM47_C1
-- name    : MBFM47_C1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T01:27:48.575473+00:00
-- url     : https://prove2.me/theorems/af66c614-e20b-591e-a2f1-8aebb332d4aa
-- title:
--   Theorem 4.7 program library (C1)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Mathlib
import Definitions.hex_8b.hex_5f.Def_SantaClausNSW_MaxMin_Machine
import Definitions.hex_79.hex_e1.Def_MultidimBFM_Section4_v2


namespace P47
open SantaClausNSW.MaxMin

structure Lay where
  H : ℕ
  QB : ℕ
  RB : ℕ
  N : ℕ
  PL : ℕ

def Lay.ok (L : Lay) : Prop := 38 ≤ L.H ∧ L.H + 16 * L.N ≤ L.QB ∧ L.QB + L.N ≤ L.RB

def Lay.AW (L : Lay) : ℕ := Nat.size (L.RB + L.N + 64)

def Lay.CW (L : Lay) : ℕ := 200 + 20 * L.AW + 2 * Nat.size L.PL

structure HS where
  sc : ℕ → ℚ
  ar : ℕ → ℕ → ℚ
  qb : ℕ → ℚ
  rb : ℕ → ℚ
  out : ℕ → ℚ
  olen : ℚ
  w : ℕ

inductive St where
  | skip
  | const (x : ℕ) (q : ℚ)
  | add (x y z : ℕ)
  | sub (x y z : ℕ)
  | mul (x y z : ℕ)
  | div (x y z : ℕ)
  | floor (x y : ℕ)

  | ld (x o i : ℕ)

  | st (o i x : ℕ)

  | qst (i x : ℕ)

  | rld (x i : ℕ)

  | query (l : ℕ)

  | ost (i x : ℕ)

  | olen (x : ℕ)
  | seq (s t : St)

  | ite (x y : ℕ) (s t : St)

  | loop (x y : ℕ) (s : St)

def upd (f : ℕ → ℚ) (x : ℕ) (q : ℚ) : ℕ → ℚ := fun j => if j = x then q else f j

def upd2 (f : ℕ → ℕ → ℚ) (o i : ℕ) (q : ℚ) : ℕ → ℕ → ℚ :=
  fun o' j => if o' = o ∧ j = i then q else f o' j

def ixOf (q : ℚ) : Option ℕ := if (⌊q⌋ : ℚ) = q ∧ 0 ≤ q then some ⌊q⌋.toNat else none

def arith (x y z : ℕ) (r : ℚ) (h : HS) : Option HS :=
  if x < 32 ∧ y < 32 ∧ z < 32 then
    some { h with sc := upd h.sc x r,
                  w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ r) }
  else none

def qList (h : HS) (len : ℕ) : List ℚ := (List.range len).map h.qb

def ansBuf (h : HS) (a : List ℚ) : ℕ → ℚ :=
  fun t => if t < a.length + 1 then ((a.length : ℚ) :: a).getD t 0 else h.rb t

def exe (L : Lay) (O : Oracle) : ℕ → St → HS → Option HS
  | 0, _, _ => none
  | _ + 1, .skip, h => some h
  | _ + 1, .const x q, h =>
    if x < 32 then some { h with sc := upd h.sc x q, w := h.w + (20 + bitSizeQ q) } else none
  | _ + 1, .add x y z, h => arith x y z (h.sc y + h.sc z) h
  | _ + 1, .sub x y z, h => arith x y z (h.sc y - h.sc z) h
  | _ + 1, .mul x y z, h => arith x y z (h.sc y * h.sc z) h
  | _ + 1, .div x y z, h => arith x y z (h.sc y / h.sc z) h
  | _ + 1, .floor x y, h =>
    if x < 32 ∧ y < 32 then
      some { h with sc := upd h.sc x (⌊h.sc y⌋ : ℚ),
                    w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ ((⌊h.sc y⌋ : ℤ) : ℚ)) }
    else none
  | _ + 1, .ld x o i, h =>
    if x < 32 ∧ o < 16 ∧ i < 32 then
      match ixOf (h.sc i) with
      | some j => if j < L.N then
          some { h with sc := upd h.sc x (h.ar o j), w := h.w + (L.CW + bitSizeQ (h.ar o j)) }
        else none
      | none => none
    else none
  | _ + 1, .st o i x, h =>
    if x < 32 ∧ o < 16 ∧ i < 32 then
      match ixOf (h.sc i) with
      | some j => if j < L.N then
          some { h with ar := upd2 h.ar o j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }
        else none
      | none => none
    else none
  | _ + 1, .qst i x, h =>
    if x < 32 ∧ i < 32 then
      match ixOf (h.sc i) with
      | some j => if j < L.N then
          some { h with qb := upd h.qb j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }
        else none
      | none => none
    else none
  | _ + 1, .rld x i, h =>
    if x < 32 ∧ i < 32 then
      match ixOf (h.sc i) with
      | some j => if j < L.N then
          some { h with sc := upd h.sc x (h.rb j), w := h.w + (L.CW + bitSizeQ (h.rb j)) }
        else none
      | none => none
    else none
  | _ + 1, .query l, h =>
    if l < 32 then
      match ixOf (h.sc l) with
      | some len => if len ≤ L.N then
          some { h with rb := ansBuf h (O (qList h len)),
                        w := h.w + (L.CW + bitSizeQ (h.sc l) + listBits (qList h len) +
                          listBits (O (qList h len))) }
        else none
      | none => none
    else none
  | _ + 1, .ost i x, h =>
    if x < 32 ∧ i < 32 then
      match ixOf (h.sc i) with
      | some j => if j < L.N then
          some { h with out := upd h.out j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }
        else none
      | none => none
    else none
  | _ + 1, .olen x, h =>
    if x < 32 then some { h with olen := h.sc x, w := h.w + (L.CW + bitSizeQ (h.sc x)) } else none
  | f + 1, .seq s t, h => (exe L O f s h).bind (exe L O f t)
  | f + 1, .ite x y s t, h =>
    if x < 32 ∧ y < 32 then
      (if h.sc x < h.sc y then exe L O f s { h with w := h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) }
       else exe L O f t { h with w := h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) })
    else none
  | f + 1, .loop x y s, h =>
    if x < 32 ∧ y < 32 then
      (if h.sc x < h.sc y then
        (exe L O f s { h with w := h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) }).bind
          (exe L O f (.loop x y s))
       else some { h with w := h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) })
    else none

def jmp (T : ℕ) : List Instr := [.const 35 0, .const 36 1, .jlt 35 36 T]

def clen : St → ℕ
  | .skip => 0
  | .const .. => 1
  | .add .. => 1
  | .sub .. => 1
  | .mul .. => 1
  | .div .. => 1
  | .floor .. => 1
  | .ld .. => 6
  | .st .. => 6
  | .qst .. => 2
  | .rld .. => 2
  | .query _ => 1
  | .ost .. => 3
  | .olen _ => 2
  | .seq s t => clen s + clen t
  | .ite _ _ s t => 1 + clen t + 3 + clen s
  | .loop _ _ s => 1 + 3 + clen s + 3

def comp : St → ℕ → List Instr
  | .skip, _ => []
  | .const x q, _ => [.const (x : ℤ) q]
  | .add x y z, _ => [.add (x : ℤ) (y : ℤ) (z : ℤ)]
  | .sub x y z, _ => [.sub (x : ℤ) (y : ℤ) (z : ℤ)]
  | .mul x y z, _ => [.mul (x : ℤ) (y : ℤ) (z : ℤ)]
  | .div x y z, _ => [.div (x : ℤ) (y : ℤ) (z : ℤ)]
  | .floor x y, _ => [.floor (x : ℤ) (y : ℤ)]
  | .ld x o i, _ => [.const 35 16, .mul 35 (i : ℤ) 35, .add 35 35 32, .const 36 (o : ℚ),
      .add 35 35 36, .load (x : ℤ) 35]
  | .st o i x, _ => [.const 35 16, .mul 35 (i : ℤ) 35, .add 35 35 32, .const 36 (o : ℚ),
      .add 35 35 36, .store 35 (x : ℤ)]
  | .qst i x, _ => [.add 35 33 (i : ℤ), .store 35 (x : ℤ)]
  | .rld x i, _ => [.add 35 34 (i : ℤ), .load (x : ℤ) 35]
  | .query l, _ => [.query 34 33 (l : ℤ)]
  | .ost i x, _ => [.const 35 (-2), .sub 35 35 (i : ℤ), .store 35 (x : ℤ)]
  | .olen x, _ => [.const 35 (-1), .store 35 (x : ℤ)]
  | .seq s t, b => comp s b ++ comp t (b + clen s)
  | .ite x y s t, b => [.jlt (x : ℤ) (y : ℤ) (b + 1 + clen t + 3)] ++ comp t (b + 1) ++
      jmp (b + 1 + clen t + 3 + clen s) ++ comp s (b + 1 + clen t + 3)
  | .loop x y s, b => [.jlt (x : ℤ) (y : ℤ) (b + 4)] ++ jmp (b + 4 + clen s + 3) ++
      comp s (b + 4) ++ jmp b

def MemRel (L : Lay) (h : HS) (m : Memory) : Prop :=
  (∀ j : ℕ, j < 32 → m (j : ℤ) = h.sc j) ∧ m 32 = (L.H : ℚ) ∧ m 33 = (L.QB : ℚ) ∧ m 34 = (L.RB : ℚ) ∧
  (∀ o : ℕ, o < 16 → ∀ i : ℕ, i < L.N → m ((L.H : ℤ) + 16 * (i : ℤ) + (o : ℤ)) = h.ar o i) ∧
  (∀ t : ℕ, t < L.N → m ((L.QB : ℤ) + (t : ℤ)) = h.qb t) ∧
  (∀ t : ℕ, t < L.N → m ((L.RB : ℤ) + (t : ℤ)) = h.rb t) ∧
  m (-1) = h.olen ∧ (∀ t : ℕ, t < L.N → m (-2 - (t : ℤ)) = h.out t)

def RelS (L : Lay) (h : HS) (s : State) : Prop :=
  s.halted = false ∧ s.work ≤ h.w ∧ MemRel L h s.mem

def Emb (P : Program) (b : ℕ) (c : List Instr) : Prop :=
  ∀ j < c.length, P.getD (b + j) Instr.halt = c.getD j Instr.halt

end P47



namespace P47
open SantaClausNSW.MaxMin

def SimA_Reach (P : Program) (O : Oracle) (s s' : State) : Prop :=
  ∃ t, run P O t s = PMF.pure s'

theorem SimA_run_add (P : Program) (O : Oracle) (a b : ℕ) (s : State) :
    run P O (a + b) s = (run P O a s).bind (run P O b) := by
  induction a generalizing s with
  | zero => simp [run, runWith]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [run, runWith] at ih ⊢
    rw [PMF.bind_bind]
    congr 1
    funext x
    exact ih x

theorem SimA_Reach_refl (P : Program) (O : Oracle) (s : State) : SimA_Reach P O s s :=
  ⟨0, by simp [run, runWith]⟩

theorem SimA_Reach_trans {P : Program} {O : Oracle} {s1 s2 s3 : State}
    (h1 : SimA_Reach P O s1 s2) (h2 : SimA_Reach P O s2 s3) : SimA_Reach P O s1 s3 := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [SimA_run_add, ha, PMF.pure_bind, hb]⟩

theorem SimA_run1 (P : Program) (O : Oracle) (s : State) : run P O 1 s = step P O s := by
  simp [run, runWith]

theorem SimA_set_eq (m : Memory) (i : ℤ) (q : ℚ) : (m.set i q) i = q := by
  simp [Memory.set]

theorem SimA_set_ne (m : Memory) (i x : ℤ) (q : ℚ) (h : x ≠ i) : (m.set i q) x = m x := by
  simp [Memory.set, h]

section steps
variable {P : Program} {O : Oracle} {s : State}

theorem SimA_S_const {i : ℤ} {q : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .const i q) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i q ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeQ q) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i q, work := s.work + 1 + (bitSizeZ i + bitSizeQ q) },
    ⟨1, by rw [SimA_run1]; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_add {i j l : ℤ} {a c r : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .add i j l) (ha : s.mem j = a) (hc : s.mem l = c)
    (hr : a + c = r) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i r ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l +
        bitSizeQ a + bitSizeQ c + bitSizeQ r) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i r, work := s.work + 1 + (bitSizeZ i + bitSizeZ j +
      bitSizeZ l + bitSizeQ a + bitSizeQ c + bitSizeQ r) },
    ⟨1, by rw [SimA_run1]; subst hr; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha, hc]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_sub {i j l : ℤ} {a c r : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .sub i j l) (ha : s.mem j = a) (hc : s.mem l = c)
    (hr : a - c = r) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i r ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l +
        bitSizeQ a + bitSizeQ c + bitSizeQ r) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i r, work := s.work + 1 + (bitSizeZ i + bitSizeZ j +
      bitSizeZ l + bitSizeQ a + bitSizeQ c + bitSizeQ r) },
    ⟨1, by rw [SimA_run1]; subst hr; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha, hc]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_mul {i j l : ℤ} {a c r : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .mul i j l) (ha : s.mem j = a) (hc : s.mem l = c)
    (hr : a * c = r) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i r ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l +
        bitSizeQ a + bitSizeQ c + bitSizeQ r) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i r, work := s.work + 1 + (bitSizeZ i + bitSizeZ j +
      bitSizeZ l + bitSizeQ a + bitSizeQ c + bitSizeQ r) },
    ⟨1, by rw [SimA_run1]; subst hr; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha, hc]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_div {i j l : ℤ} {a c r : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .div i j l) (ha : s.mem j = a) (hc : s.mem l = c)
    (hr : a / c = r) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i r ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l +
        bitSizeQ a + bitSizeQ c + bitSizeQ r) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i r, work := s.work + 1 + (bitSizeZ i + bitSizeZ j +
      bitSizeZ l + bitSizeQ a + bitSizeQ c + bitSizeQ r) },
    ⟨1, by rw [SimA_run1]; subst hr; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha, hc]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_floor {i j : ℤ} {a : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .floor i j) (ha : s.mem j = a) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i (⌊a⌋ : ℚ) ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j +
        bitSizeQ a + bitSizeQ ((⌊a⌋ : ℤ) : ℚ)) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i (⌊a⌋ : ℚ), work := s.work + 1 + (bitSizeZ i +
      bitSizeZ j + bitSizeQ a + bitSizeQ ((⌊a⌋ : ℤ) : ℚ)) },
    ⟨1, by rw [SimA_run1]; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_load {i j z : ℤ} {v : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .load i j) (ha : s.mem j = (z : ℚ)) (hv : s.mem z = v) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set i v ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j +
        bitSizeQ (z : ℚ) + bitSizeZ z + bitSizeQ v) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set i v, work := s.work + 1 + (bitSizeZ i +
      bitSizeZ j + bitSizeQ (z : ℚ) + bitSizeZ z + bitSizeQ v) },
    ⟨1, by rw [SimA_run1]; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha, hv]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_store {i j z : ℤ} {v : ℚ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .store i j) (ha : s.mem i = (z : ℚ)) (hv : s.mem j = v) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = s.mem.set z v ∧ s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j +
        bitSizeQ (z : ℚ) + bitSizeZ z + bitSizeQ v) :=
  ⟨{ s with pc := s.pc + 1, mem := s.mem.set z v, work := s.work + 1 + (bitSizeZ i +
      bitSizeZ j + bitSizeQ (z : ℚ) + bitSizeZ z + bitSizeQ v) },
    ⟨1, by rw [SimA_run1]; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [ha, hv]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_jlt {i j : ℤ} {T : ℕ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .jlt i j T) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧
      s'.pc = (if s.mem i < s.mem j then T else s.pc + 1) ∧
      s'.mem = s.mem ∧ s'.work = s.work + 1 + bitSizeZ i + bitSizeZ j + bitSizeQ (s.mem i) +
        bitSizeQ (s.mem j) + Nat.size T :=
  ⟨{ s with pc := if s.mem i < s.mem j then T else s.pc + 1,
            work := s.work + 1 + bitSizeZ i + bitSizeZ j + bitSizeQ (s.mem i) +
              bitSizeQ (s.mem j) + Nat.size T },
    ⟨1, by rw [SimA_run1]; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]⟩, hs, rfl, rfl, rfl⟩

theorem SimA_S_query {i j l : ℤ} {D B n : ℕ} (hs : s.halted = false)
    (hP : P.getD s.pc Instr.halt = .query i j l) (hi : s.mem i = (D : ℚ))
    (hj : s.mem j = (B : ℚ)) (hl : s.mem l = (n : ℚ)) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = s.pc + 1 ∧
      s'.mem = writeList s.mem (D : ℤ) (((O (readList s.mem (B : ℤ) n)).length : ℚ) ::
        O (readList s.mem (B : ℤ) n)) ∧
      s'.work = s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (D : ℚ) +
        bitSizeQ (B : ℚ) + bitSizeQ (n : ℚ) + listBits (readList s.mem (B : ℤ) n) +
        listBits (O (readList s.mem (B : ℤ) n))) :=
  ⟨{ s with pc := s.pc + 1,
            mem := writeList s.mem (D : ℤ) (((O (readList s.mem (B : ℤ) n)).length : ℚ) ::
              O (readList s.mem (B : ℤ) n)),
            work := s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (D : ℚ) +
              bitSizeQ (B : ℚ) + bitSizeQ (n : ℚ) + listBits (readList s.mem (B : ℤ) n) +
              listBits (O (readList s.mem (B : ℤ) n))),
            queries := s.queries + 1 },
    ⟨1, by rw [SimA_run1]; simp only [step, stepWith, hs, Bool.false_eq_true, if_false, hP]; simp [hi, hj, hl]⟩, hs, rfl, rfl, rfl⟩

end steps

theorem SimA_bZ_le (z : ℤ) (n : ℕ) (h : z.natAbs ≤ n) : bitSizeZ z ≤ Nat.size n :=
  Nat.size_le_size h

theorem SimA_bQ_int (z : ℤ) : bitSizeQ (z : ℚ) = Nat.size z.natAbs + 1 := by
  simp [bitSizeQ, Rat.num_intCast, Rat.den_intCast]

theorem SimA_bQ_le (z : ℤ) (q : ℚ) (hq : q = (z : ℚ)) (n : ℕ) (h : z.natAbs ≤ n) :
    bitSizeQ q ≤ Nat.size n + 1 := by
  subst hq; rw [SimA_bQ_int]; exact Nat.succ_le_succ (Nat.size_le_size h)

theorem SimA_size63 : Nat.size 63 ≤ 6 := Nat.size_le.2 (by norm_num)

theorem SimA_bZ_lit (z : ℤ) (h : z.natAbs ≤ 63) : bitSizeZ z ≤ 6 :=
  le_trans (SimA_bZ_le z 63 h) SimA_size63

theorem SimA_bQ_lit (z : ℤ) (q : ℚ) (hq : q = (z : ℚ)) (h : z.natAbs ≤ 63) : bitSizeQ q ≤ 7 :=
  le_trans (SimA_bQ_le z q hq 63 h) (by have := SimA_size63; omega)

theorem SimA_bZ_AW (L : Lay) (z : ℤ) (h : z.natAbs ≤ L.RB + L.N + 64) : bitSizeZ z ≤ L.AW :=
  SimA_bZ_le z _ h

theorem SimA_bQ_AW (L : Lay) (z : ℤ) (q : ℚ) (hq : q = (z : ℚ)) (h : z.natAbs ≤ L.RB + L.N + 64) :
    bitSizeQ q ≤ L.AW + 1 :=
  SimA_bQ_le z q hq _ h

theorem SimA_size_PL (L : Lay) (T : ℕ) (h : T ≤ L.PL) : Nat.size T ≤ Nat.size L.PL :=
  Nat.size_le_size h

def SimA_Tmp (m m' : Memory) : Prop := ∀ a : ℤ, a ≠ 35 → a ≠ 36 → m' a = m a

theorem SimA_Tmp_refl (m : Memory) : SimA_Tmp m m := fun _ _ _ => rfl

theorem SimA_Tmp_set {m m' : Memory} (hT : SimA_Tmp m m') (k : ℤ) (hk : k = 35 ∨ k = 36) (q : ℚ) :
    SimA_Tmp m (m'.set k q) := by
  intro a h1 h2
  rw [SimA_set_ne _ _ _ _ (by omega)]
  exact hT a h1 h2

theorem SimA_Tmp_trans {m1 m2 m3 : Memory} (h1 : SimA_Tmp m1 m2) (h2 : SimA_Tmp m2 m3) :
    SimA_Tmp m1 m3 := fun a ha hb => (h2 a ha hb).trans (h1 a ha hb)

theorem SimA_MR_tmp {L : Lay} (hL : L.ok) {h : HS} {m m' : Memory} (hm : MemRel L h m)
    (hT : SimA_Tmp m m') : MemRel L h m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o ho i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [hT _ (by omega) (by omega)]; exact h1 j hj
  · rw [hT _ (by omega) (by omega)]; exact h2
  · rw [hT _ (by omega) (by omega)]; exact h3
  · rw [hT _ (by omega) (by omega)]; exact h4
  · rw [hT _ (by omega) (by omega)]; exact h5 o ho i hi
  · rw [hT _ (by omega) (by omega)]; exact h6 t ht
  · rw [hT _ (by omega) (by omega)]; exact h7 t ht
  · rw [hT _ (by omega) (by omega)]; exact h8
  · rw [hT _ (by omega) (by omega)]; exact h9 t ht

theorem SimA_MR_sc {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m) {x : ℕ}
    (hx : x < 32) (q : ℚ) (w' : ℕ) :
    MemRel L { h with sc := upd h.sc x q, w := w' } (m.set (x : ℤ) q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o ho i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · simp only [upd]
    by_cases hjx : j = x
    · subst hjx; simp [SimA_set_eq]
    · rw [SimA_set_ne _ _ _ _ (by omega), if_neg hjx]; exact h1 j hj
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h2
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h3
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h4
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h5 o ho i hi
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h6 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h7 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h8
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h9 t ht

theorem SimA_MR_ar {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m) {o j : ℕ}
    (ho : o < 16) (hj : j < L.N) (q : ℚ) (w' : ℕ) :
    MemRel L { h with ar := upd2 h.ar o j q, w := w' }
      (m.set ((L.H : ℤ) + 16 * (j : ℤ) + (o : ℤ)) q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o' ho' i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h1 j hj
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h2
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h3
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h4
  · simp only [upd2]
    by_cases hc : o' = o ∧ i = j
    · obtain ⟨rfl, rfl⟩ := hc; simp [SimA_set_eq]
    · rw [SimA_set_ne _ _ _ _ (by omega), if_neg hc]; exact h5 o' ho' i hi
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h6 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h7 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h8
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h9 t ht

theorem SimA_MR_qb {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m) {j : ℕ}
    (hj : j < L.N) (q : ℚ) (w' : ℕ) :
    MemRel L { h with qb := upd h.qb j q, w := w' } (m.set ((L.QB : ℤ) + (j : ℤ)) q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o' ho' i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h1 j hj
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h2
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h3
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h4
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h5 o' ho' i hi
  · simp only [upd]
    by_cases hc : t = j
    · subst hc; simp [SimA_set_eq]
    · rw [SimA_set_ne _ _ _ _ (by omega), if_neg hc]; exact h6 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h7 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h8
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h9 t ht

theorem SimA_MR_out {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m) {j : ℕ}
    (hj : j < L.N) (q : ℚ) (w' : ℕ) :
    MemRel L { h with out := upd h.out j q, w := w' } (m.set (-2 - (j : ℤ)) q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o' ho' i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h1 j hj
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h2
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h3
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h4
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h5 o' ho' i hi
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h6 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h7 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h8
  · simp only [upd]
    by_cases hc : t = j
    · subst hc; simp [SimA_set_eq]
    · rw [SimA_set_ne _ _ _ _ (by omega), if_neg hc]; exact h9 t ht

theorem SimA_MR_olen {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m)
    (q : ℚ) (w' : ℕ) :
    MemRel L { h with olen := q, w := w' } (m.set (-1) q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o' ho' i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h1 j hj
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h2
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h3
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h4
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h5 o' ho' i hi
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h6 t ht
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h7 t ht
  · exact SimA_set_eq _ _ _
  · rw [SimA_set_ne _ _ _ _ (by omega)]; exact h9 t ht

theorem SimA_wl_lo (m : Memory) (B x : ℤ) (l : List ℚ) (hx : x < B) : writeList m B l x = m x := by
  simp only [writeList]; rw [if_neg (by omega)]

theorem SimA_MR_query {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m)
    (a : List ℚ) (w' : ℕ) :
    MemRel L { h with rb := ansBuf h a, w := w' }
      (writeList m (L.RB : ℤ) (((a.length : ℚ)) :: a)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o' ho' i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h1 j hj
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h2
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h3
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h4
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h5 o' ho' i hi
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h6 t ht
  · simp only [writeList, ansBuf, List.length_cons]
    by_cases hc : t < a.length + 1
    · rw [if_pos (by omega), if_pos hc]
      congr 1; omega
    · rw [if_neg (by omega), if_neg hc]; exact h7 t ht
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h8
  · rw [SimA_wl_lo _ _ _ _ (by omega)]; exact h9 t ht

theorem SimA_readList_qb {L : Lay} {h : HS} {m : Memory} (hm : MemRel L h m) {n : ℕ}
    (hn : n ≤ L.N) : readList m (L.QB : ℤ) n = qList h n := by
  simp [readList, qList]
  rw [List.map_flatMap]
  have e : ∀ (l : List ℕ) (g : ℕ → ℚ), List.flatMap (fun a => [g a]) l = l.map g := by
    intro l g; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [List.map_cons, List.map_nil]
  rw [e]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  exact hm.2.2.2.2.2.1 t (by omega)

theorem SimA_clen (S : St) (b : ℕ) : (comp S b).length = clen S := by
  induction S generalizing b with
  | seq s t ihs iht => simp [comp, clen, ihs, iht]
  | ite x y s t ihs iht => simp [comp, clen, ihs, iht, jmp]; omega
  | loop x y s ih => simp [comp, clen, ih, jmp]; omega
  | _ => simp [comp, clen]

theorem SimA_Emb_app {P : Program} {b : ℕ} {l1 l2 : List Instr} (h : Emb P b (l1 ++ l2)) :
    Emb P b l1 ∧ Emb P (b + l1.length) l2 := by
  constructor
  · intro j hj
    rw [h j (by simp; omega), List.getD_append _ _ _ _ hj]
  · intro j hj
    rw [Nat.add_assoc, h (l1.length + j) (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
    simp

theorem SimA_Emb_at {P : Program} {b : ℕ} {c : List Instr} (hE : Emb P b c) {s : State} (j : ℕ)
    (hj : j < c.length) (hpc : s.pc = b + j) : P.getD s.pc Instr.halt = c.getD j Instr.halt := by
  rw [hpc]; exact hE j hj

theorem SimA_ixOf {q : ℚ} {j : ℕ} (h : ixOf q = some j) : q = (j : ℚ) := by
  unfold ixOf at h
  split_ifs at h with hc
  obtain ⟨h1, h2⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  have h3 : 0 ≤ ⌊q⌋ := Int.floor_nonneg.2 h2
  rw [← h1]
  have : ((⌊q⌋.toNat : ℕ) : ℤ) = ⌊q⌋ := Int.toNat_of_nonneg h3
  exact_mod_cast this.symm

def SimA_Post (L : Lay) (P : Program) (O : Oracle) (s : State) (h' : HS) (d e : ℕ) : Prop :=
  ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ MemRel L h' s'.mem ∧ s'.work + d ≤ h'.w ∧
    s'.pc = e

theorem SimA_jmp {P : Program} {O : Oracle} {s : State} {p T : ℕ} (hE : Emb P p (jmp T))
    (hpc : s.pc = p) (hs : s.halted = false) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = T ∧ SimA_Tmp s.mem s'.mem ∧
      s'.work ≤ s.work + 60 + Nat.size T := by
  have g0 : P.getD s.pc Instr.halt = .const 35 0 := SimA_Emb_at hE 0 (by simp [jmp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_const (O := O) hs g0
  have g1 : P.getD s1.pc Instr.halt = .const 36 1 := SimA_Emb_at hE 1 (by simp [jmp]) (by omega)
  obtain ⟨s2, r2, hs2, hp2, hm2, hw2⟩ := SimA_S_const (O := O) hs1 g1
  have g2 : P.getD s2.pc Instr.halt = .jlt 35 36 T := SimA_Emb_at hE 2 (by simp [jmp]) (by omega)
  obtain ⟨s3, r3, hs3, hp3, hm3, hw3⟩ := SimA_S_jlt (O := O) hs2 g2
  have e35 : s2.mem 35 = 0 := by rw [hm2, SimA_set_ne _ _ _ _ (by decide), hm1, SimA_set_eq]
  have e36 : s2.mem 36 = 1 := by rw [hm2, SimA_set_eq]
  refine ⟨s3, SimA_Reach_trans r1 (SimA_Reach_trans r2 r3), hs3, ?_, ?_, ?_⟩
  · rw [hp3, e35, e36, if_pos (by norm_num)]
  · rw [hm3, hm2, hm1]
    exact SimA_Tmp_set (SimA_Tmp_set (SimA_Tmp_refl _) 35 (by simp) _) 36 (by simp) _
  · rw [e35, e36] at hw3
    have b1 := SimA_bZ_lit 35 (by decide)
    have b2 := SimA_bZ_lit 36 (by decide)
    have b3 := SimA_bQ_lit 0 0 (by norm_num) (by decide)
    have b4 := SimA_bQ_lit 1 1 (by norm_num) (by decide)
    omega

theorem SimA_addr {L : Lay} (hL : L.ok) {P : Program} {O : Oracle} {s : State} {p i o j : ℕ}
    (hE : Emb P p [.const 35 16, .mul 35 (i : ℤ) 35, .add 35 35 32, .const 36 (o : ℚ),
      .add 35 35 36]) (hpc : s.pc = p) (hs : s.halted = false) (hi : i < 32) (ho : o < 16)
    (hj : j < L.N) (hmi : s.mem (i : ℤ) = (j : ℚ)) (hm32 : s.mem 32 = (L.H : ℚ)) :
    ∃ s', SimA_Reach P O s s' ∧ s'.halted = false ∧ s'.pc = p + 5 ∧ SimA_Tmp s.mem s'.mem ∧
      s'.mem 35 = (((L.H + 16 * j + o : ℕ) : ℤ) : ℚ) ∧ s'.work ≤ s.work + 110 + 7 * L.AW := by
  obtain ⟨hH, hQ, hR⟩ := hL
  have g0 : P.getD s.pc Instr.halt = .const 35 16 := SimA_Emb_at hE 0 (by simp) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_const (O := O) hs g0
  have g1 : P.getD s1.pc Instr.halt = .mul 35 (i : ℤ) 35 := SimA_Emb_at hE 1 (by simp) (by omega)
  obtain ⟨s2, r2, hs2, hp2, hm2, hw2⟩ := SimA_S_mul (O := O) (a := (j : ℚ)) (c := 16) (r := (((16 * j : ℕ) : ℤ) : ℚ)) hs1 g1
    (by rw [hm1, SimA_set_ne _ _ _ _ (by omega)]; exact hmi) (by rw [hm1, SimA_set_eq])
    (by push_cast; ring)
  have g2 : P.getD s2.pc Instr.halt = .add 35 35 32 := SimA_Emb_at hE 2 (by simp) (by omega)
  obtain ⟨s3, r3, hs3, hp3, hm3, hw3⟩ := SimA_S_add (O := O)
    (a := (((16 * j : ℕ) : ℤ) : ℚ)) (c := (L.H : ℚ)) (r := (((L.H + 16 * j : ℕ) : ℤ) : ℚ)) hs2 g2 (by rw [hm2, SimA_set_eq])
    (by rw [hm2, SimA_set_ne _ _ _ _ (by decide), hm1, SimA_set_ne _ _ _ _ (by decide)]; exact hm32)
    (by push_cast; ring)
  have g3 : P.getD s3.pc Instr.halt = .const 36 (o : ℚ) := SimA_Emb_at hE 3 (by simp) (by omega)
  obtain ⟨s4, r4, hs4, hp4, hm4, hw4⟩ := SimA_S_const (O := O) hs3 g3
  have g4 : P.getD s4.pc Instr.halt = .add 35 35 36 := SimA_Emb_at hE 4 (by simp) (by omega)
  obtain ⟨s5, r5, hs5, hp5, hm5, hw5⟩ := SimA_S_add (O := O)
    (a := (((L.H + 16 * j : ℕ) : ℤ) : ℚ)) (c := (o : ℚ))
    (r := (((L.H + 16 * j + o : ℕ) : ℤ) : ℚ)) hs4 g4
    (by rw [hm4, SimA_set_ne _ _ _ _ (by decide), hm3, SimA_set_eq]) (by rw [hm4, SimA_set_eq])
    (by push_cast; ring)
  refine ⟨s5, SimA_Reach_trans r1 (SimA_Reach_trans r2 (SimA_Reach_trans r3
    (SimA_Reach_trans r4 r5))), hs5, by omega, ?_, by rw [hm5, SimA_set_eq], ?_⟩
  · rw [hm5, hm4, hm3, hm2, hm1]
    exact SimA_Tmp_set (SimA_Tmp_set (SimA_Tmp_set (SimA_Tmp_set (SimA_Tmp_set (SimA_Tmp_refl _)
      35 (by simp) _) 35 (by simp) _) 35 (by simp) _) 36 (by simp) _) 35 (by simp) _
  · have b1 := SimA_bZ_lit 35 (by decide)
    have b2 := SimA_bZ_lit 36 (by decide)
    have b3 := SimA_bZ_lit 32 (by decide)
    have b4 := SimA_bQ_lit 16 16 (by norm_num) (by decide)
    have b5 := SimA_bZ_lit (i : ℤ) (by omega)
    have b6 := SimA_bQ_lit (o : ℤ) (o : ℚ) (by norm_num) (by omega)
    have c1 := SimA_bQ_AW L (j : ℤ) (j : ℚ) (by norm_num) (by omega)
    have c2 := SimA_bQ_AW L _ (((16 * j : ℕ) : ℤ) : ℚ) rfl (by omega)
    have c3 := SimA_bQ_AW L _ (((L.H + 16 * j : ℕ) : ℤ) : ℚ) rfl (by omega)
    have c4 := SimA_bQ_AW L _ (((L.H + 16 * j + o : ℕ) : ℤ) : ℚ) rfl (by omega)
    have c5 := SimA_bQ_AW L (L.H : ℤ) (L.H : ℚ) (by norm_num) (by omega)
    omega

section prims
variable {L : Lay} {P : Program} {O : Oracle} {s : State} {h : HS} {b d : ℕ}

theorem SimA_P_const (hL : L.ok) {x : ℕ} {q : ℚ} (hx : x < 32) (hE : Emb P b (comp (.const x q) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s { h with sc := upd h.sc x q, w := h.w + (20 + bitSizeQ q) } d
      (b + clen (.const x q)) := by
  have g0 : P.getD s.pc Instr.halt = .const (x : ℤ) q := SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_const (O := O) hs g0
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_sc hL hm hx _ _, ?_, by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  simp only
  omega

theorem SimA_P_add (hL : L.ok) {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (hE : Emb P b (comp (.add x y z) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (h.sc y + h.sc z),
        w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) }) d
      (b + clen (.add x y z)) := by
  have g0 : P.getD s.pc Instr.halt = .add (x : ℤ) (y : ℤ) (z : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_add (O := O) (a := h.sc y) (c := h.sc z) hs g0
    (hm.1 y hy) (hm.1 z hz) rfl
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_sc hL hm hx _ _, ?_, by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit (y : ℤ) (by omega)
  have b3 := SimA_bZ_lit (z : ℤ) (by omega)
  simp only
  omega

theorem SimA_P_sub (hL : L.ok) {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (hE : Emb P b (comp (.sub x y z) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (h.sc y - h.sc z),
        w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) }) d
      (b + clen (.sub x y z)) := by
  have g0 : P.getD s.pc Instr.halt = .sub (x : ℤ) (y : ℤ) (z : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_sub (O := O) (a := h.sc y) (c := h.sc z) hs g0
    (hm.1 y hy) (hm.1 z hz) rfl
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_sc hL hm hx _ _, ?_, by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit (y : ℤ) (by omega)
  have b3 := SimA_bZ_lit (z : ℤ) (by omega)
  simp only
  omega

theorem SimA_P_mul (hL : L.ok) {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (hE : Emb P b (comp (.mul x y z) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (h.sc y * h.sc z),
        w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) }) d
      (b + clen (.mul x y z)) := by
  have g0 : P.getD s.pc Instr.halt = .mul (x : ℤ) (y : ℤ) (z : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_mul (O := O) (a := h.sc y) (c := h.sc z) hs g0
    (hm.1 y hy) (hm.1 z hz) rfl
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_sc hL hm hx _ _, ?_, by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit (y : ℤ) (by omega)
  have b3 := SimA_bZ_lit (z : ℤ) (by omega)
  simp only
  omega

theorem SimA_P_div (hL : L.ok) {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (hE : Emb P b (comp (.div x y z) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (h.sc y / h.sc z),
        w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) }) d
      (b + clen (.div x y z)) := by
  have g0 : P.getD s.pc Instr.halt = .div (x : ℤ) (y : ℤ) (z : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_div (O := O) (a := h.sc y) (c := h.sc z) hs g0
    (hm.1 y hy) (hm.1 z hz) rfl
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_sc hL hm hx _ _, ?_, by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit (y : ℤ) (by omega)
  have b3 := SimA_bZ_lit (z : ℤ) (by omega)
  simp only
  omega

theorem SimA_P_floor (hL : L.ok) {x y : ℕ} (hx : x < 32) (hy : y < 32)
    (hE : Emb P b (comp (.floor x y) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (⌊h.sc y⌋ : ℚ),
        w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ ((⌊h.sc y⌋ : ℤ) : ℚ)) }) d
      (b + clen (.floor x y)) := by
  have g0 : P.getD s.pc Instr.halt = .floor (x : ℤ) (y : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_floor (O := O) hs g0 (hm.1 y hy)
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_sc hL hm hx _ _, ?_, by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit (y : ℤ) (by omega)
  simp only
  omega

theorem SimA_P_ld (hL : L.ok) {x o i j : ℕ} (hx : x < 32) (ho : o < 16) (hi : i < 32)
    (hix : h.sc i = (j : ℚ)) (hj : j < L.N) (hE : Emb P b (comp (.ld x o i) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (h.ar o j),
        w := h.w + (L.CW + bitSizeQ (h.ar o j)) }) d (b + clen (.ld x o i)) := by
  have hE' := SimA_Emb_app (l1 := [.const 35 16, .mul 35 (i : ℤ) 35, .add 35 35 32,
    .const 36 (o : ℚ), .add 35 35 36]) (l2 := [.load (x : ℤ) 35]) hE
  obtain ⟨s5, r5, hs5, hp5, hT, h35, hw5⟩ := SimA_addr (O := O) hL hE'.1 hpc hs hi ho hj
    (by rw [hm.1 i hi, hix]) hm.2.1
  have hz : (((L.H + 16 * j + o : ℕ) : ℤ)) = (L.H : ℤ) + 16 * (j : ℤ) + (o : ℤ) := by push_cast; ring
  have g5 : P.getD s5.pc Instr.halt = .load (x : ℤ) 35 :=
    SimA_Emb_at hE'.2 0 (by simp) (by simp; omega)
  obtain ⟨hH, hQ, hR⟩ := hL
  obtain ⟨s6, r6, hs6, hp6, hm6, hw6⟩ := SimA_S_load (O := O) (v := h.ar o j) hs5 g5 h35
    (by rw [hT _ (by omega) (by omega), hz]; exact hm.2.2.2.2.1 o ho j hj)
  refine ⟨s6, SimA_Reach_trans r5 r6, hs6,
    by rw [hm6]; exact SimA_MR_sc ⟨hH, hQ, hR⟩ (SimA_MR_tmp ⟨hH, hQ, hR⟩ hm hT) hx _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit 35 (by decide)
  have c1 := SimA_bQ_AW L _ (((L.H + 16 * j + o : ℕ) : ℤ) : ℚ) rfl (by omega)
  have c2 := SimA_bZ_AW L (((L.H + 16 * j + o : ℕ) : ℤ)) (by omega)
  simp only [Lay.CW]
  omega

theorem SimA_P_st (hL : L.ok) {x o i j : ℕ} (hx : x < 32) (ho : o < 16) (hi : i < 32)
    (hix : h.sc i = (j : ℚ)) (hj : j < L.N) (hE : Emb P b (comp (.st o i x) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        ar := upd2 h.ar o j (h.sc x),
        w := h.w + (L.CW + bitSizeQ (h.sc x)) }) d (b + clen (.st o i x)) := by
  have hE' := SimA_Emb_app (l1 := [.const 35 16, .mul 35 (i : ℤ) 35, .add 35 35 32,
    .const 36 (o : ℚ), .add 35 35 36]) (l2 := [.store 35 (x : ℤ)]) hE
  obtain ⟨s5, r5, hs5, hp5, hT, h35, hw5⟩ := SimA_addr (O := O) hL hE'.1 hpc hs hi ho hj
    (by rw [hm.1 i hi, hix]) hm.2.1
  have hz : (((L.H + 16 * j + o : ℕ) : ℤ)) = (L.H : ℤ) + 16 * (j : ℤ) + (o : ℤ) := by push_cast; ring
  have g5 : P.getD s5.pc Instr.halt = .store 35 (x : ℤ) :=
    SimA_Emb_at hE'.2 0 (by simp) (by simp; omega)
  obtain ⟨hH, hQ, hR⟩ := hL
  obtain ⟨s6, r6, hs6, hp6, hm6, hw6⟩ := SimA_S_store (O := O) (v := h.sc x) hs5 g5 h35
    (by rw [hT _ (by omega) (by omega)]; exact hm.1 x hx)
  refine ⟨s6, SimA_Reach_trans r5 r6, hs6,
    by rw [hm6, hz]; exact SimA_MR_ar ⟨hH, hQ, hR⟩ (SimA_MR_tmp ⟨hH, hQ, hR⟩ hm hT) ho hj _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit 35 (by decide)
  have c1 := SimA_bQ_AW L _ (((L.H + 16 * j + o : ℕ) : ℤ) : ℚ) rfl (by omega)
  have c2 := SimA_bZ_AW L (((L.H + 16 * j + o : ℕ) : ℤ)) (by omega)
  simp only [Lay.CW]
  omega

theorem SimA_P_qst (hL : L.ok) {i x j : ℕ} (hx : x < 32) (hi : i < 32)
    (hix : h.sc i = (j : ℚ)) (hj : j < L.N) (hE : Emb P b (comp (.qst i x) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        qb := upd h.qb j (h.sc x),
        w := h.w + (L.CW + bitSizeQ (h.sc x)) }) d (b + clen (.qst i x)) := by
  obtain ⟨hH, hQ, hR⟩ := hL
  have g0 : P.getD s.pc Instr.halt = .add 35 33 (i : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_add (O := O) (a := (L.QB : ℚ)) (c := (j : ℚ))
    (r := (((L.QB + j : ℕ) : ℤ) : ℚ)) hs g0 hm.2.2.1 (by rw [hm.1 i hi, hix]) (by push_cast; ring)
  have g1 : P.getD s1.pc Instr.halt = .store 35 (x : ℤ) :=
    SimA_Emb_at hE 1 (by simp [comp]) (by omega)
  obtain ⟨s2, r2, hs2, hp2, hm2, hw2⟩ := SimA_S_store (O := O) (z := ((L.QB + j : ℕ) : ℤ))
    (v := h.sc x) hs1 g1 (by rw [hm1, SimA_set_eq])
    (by rw [hm1, SimA_set_ne _ _ _ _ (by omega)]; exact hm.1 x hx)
  have hz : (((L.QB + j : ℕ) : ℤ)) = (L.QB : ℤ) + (j : ℤ) := by push_cast; ring
  refine ⟨s2, SimA_Reach_trans r1 r2, hs2,
    by
      rw [hm2, hm1, hz]
      exact SimA_MR_qb ⟨hH, hQ, hR⟩ (SimA_MR_tmp ⟨hH, hQ, hR⟩ hm
        (SimA_Tmp_set (SimA_Tmp_refl _) 35 (by simp) _)) hj _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b1' := SimA_bZ_lit (i : ℤ) (by omega)
  have b2 := SimA_bZ_lit 35 (by decide)
  have b3 := SimA_bZ_lit 33 (by decide)
  have c1 := SimA_bQ_AW L _ (((L.QB + j : ℕ) : ℤ) : ℚ) rfl (by omega)
  have c2 := SimA_bZ_AW L (((L.QB + j : ℕ) : ℤ)) (by omega)
  have c3 := SimA_bQ_AW L (L.QB : ℤ) (L.QB : ℚ) (by norm_num) (by omega)
  have c4 := SimA_bQ_AW L (j : ℤ) (j : ℚ) (by norm_num) (by omega)
  simp only [Lay.CW]
  omega

theorem SimA_P_rld (hL : L.ok) {x i j : ℕ} (hx : x < 32) (hi : i < 32)
    (hix : h.sc i = (j : ℚ)) (hj : j < L.N) (hE : Emb P b (comp (.rld x i) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        sc := upd h.sc x (h.rb j),
        w := h.w + (L.CW + bitSizeQ (h.rb j)) }) d (b + clen (.rld x i)) := by
  obtain ⟨hH, hQ, hR⟩ := hL
  have g0 : P.getD s.pc Instr.halt = .add 35 34 (i : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_add (O := O) (a := (L.RB : ℚ)) (c := (j : ℚ))
    (r := (((L.RB + j : ℕ) : ℤ) : ℚ)) hs g0 hm.2.2.2.1 (by rw [hm.1 i hi, hix])
    (by push_cast; ring)
  have g1 : P.getD s1.pc Instr.halt = .load (x : ℤ) 35 :=
    SimA_Emb_at hE 1 (by simp [comp]) (by omega)
  have hz : (((L.RB + j : ℕ) : ℤ)) = (L.RB : ℤ) + (j : ℤ) := by push_cast; ring
  obtain ⟨s2, r2, hs2, hp2, hm2, hw2⟩ := SimA_S_load (O := O) (z := ((L.RB + j : ℕ) : ℤ))
    (v := h.rb j) hs1 g1 (by rw [hm1, SimA_set_eq])
    (by rw [hm1, SimA_set_ne _ _ _ _ (by omega), hz]; exact hm.2.2.2.2.2.2.1 j hj)
  refine ⟨s2, SimA_Reach_trans r1 r2, hs2,
    by
      rw [hm2, hm1]
      exact SimA_MR_sc ⟨hH, hQ, hR⟩ (SimA_MR_tmp ⟨hH, hQ, hR⟩ hm
        (SimA_Tmp_set (SimA_Tmp_refl _) 35 (by simp) _)) hx _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b1' := SimA_bZ_lit (i : ℤ) (by omega)
  have b2 := SimA_bZ_lit 35 (by decide)
  have b3 := SimA_bZ_lit 34 (by decide)
  have c1 := SimA_bQ_AW L _ (((L.RB + j : ℕ) : ℤ) : ℚ) rfl (by omega)
  have c2 := SimA_bZ_AW L (((L.RB + j : ℕ) : ℤ)) (by omega)
  have c3 := SimA_bQ_AW L (L.RB : ℤ) (L.RB : ℚ) (by norm_num) (by omega)
  have c4 := SimA_bQ_AW L (j : ℤ) (j : ℚ) (by norm_num) (by omega)
  simp only [Lay.CW]
  omega

theorem SimA_P_query (hL : L.ok) {l n : ℕ} (hl : l < 32)
    (hix : h.sc l = (n : ℚ)) (hn : n ≤ L.N) (hE : Emb P b (comp (.query l) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        rb := ansBuf h (O (qList h n)),
        w := h.w + (L.CW + bitSizeQ (h.sc l) + listBits (qList h n) +
          listBits (O (qList h n))) }) d (b + clen (.query l)) := by
  have g0 : P.getD s.pc Instr.halt = .query 34 33 (l : ℤ) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_query (O := O) (D := L.RB) (B := L.QB) (n := n)
    hs g0 hm.2.2.2.1 hm.2.2.1 (by rw [hm.1 l hl, hix])
  rw [SimA_readList_qb hm hn] at hm1 hw1
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨s1, r1, hs1, by rw [hm1]; exact SimA_MR_query ⟨hH, hQ, hR⟩ hm _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (l : ℤ) (by omega)
  have b2 := SimA_bZ_lit 34 (by decide)
  have b3 := SimA_bZ_lit 33 (by decide)
  have c3 := SimA_bQ_AW L (L.RB : ℤ) (L.RB : ℚ) (by norm_num) (by omega)
  have c4 := SimA_bQ_AW L (L.QB : ℤ) (L.QB : ℚ) (by norm_num) (by omega)
  rw [← hix] at hw1
  simp only [Lay.CW]
  omega

theorem SimA_P_ost (hL : L.ok) {i x j : ℕ} (hx : x < 32) (hi : i < 32)
    (hix : h.sc i = (j : ℚ)) (hj : j < L.N) (hE : Emb P b (comp (.ost i x) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        out := upd h.out j (h.sc x),
        w := h.w + (L.CW + bitSizeQ (h.sc x)) }) d (b + clen (.ost i x)) := by
  obtain ⟨hH, hQ, hR⟩ := hL
  have g0 : P.getD s.pc Instr.halt = .const 35 (-2) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_const (O := O) hs g0
  have g1 : P.getD s1.pc Instr.halt = .sub 35 35 (i : ℤ) :=
    SimA_Emb_at hE 1 (by simp [comp]) (by omega)
  obtain ⟨s2, r2, hs2, hp2, hm2, hw2⟩ := SimA_S_sub (O := O) (a := -2) (c := (j : ℚ))
    (r := ((-2 - (j : ℤ) : ℤ) : ℚ)) hs1 g1 (by rw [hm1, SimA_set_eq])
    (by rw [hm1, SimA_set_ne _ _ _ _ (by omega), hm.1 i hi, hix]) (by push_cast; ring)
  have g2 : P.getD s2.pc Instr.halt = .store 35 (x : ℤ) :=
    SimA_Emb_at hE 2 (by simp [comp]) (by omega)
  obtain ⟨s3, r3, hs3, hp3, hm3, hw3⟩ := SimA_S_store (O := O) (z := -2 - (j : ℤ))
    (v := h.sc x) hs2 g2 (by rw [hm2, SimA_set_eq])
    (by rw [hm2, SimA_set_ne _ _ _ _ (by omega), hm1, SimA_set_ne _ _ _ _ (by omega)]
        exact hm.1 x hx)
  refine ⟨s3, SimA_Reach_trans r1 (SimA_Reach_trans r2 r3), hs3,
    by
      rw [hm3, hm2, hm1]
      exact SimA_MR_out ⟨hH, hQ, hR⟩ (SimA_MR_tmp ⟨hH, hQ, hR⟩ hm
        (SimA_Tmp_set (SimA_Tmp_set (SimA_Tmp_refl _) 35 (by simp) _) 35 (by simp) _)) hj _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b1' := SimA_bZ_lit (i : ℤ) (by omega)
  have b2 := SimA_bZ_lit 35 (by decide)
  have b3 := SimA_bQ_lit (-2) (-2) (by norm_num) (by decide)
  have c1 := SimA_bQ_AW L _ (((-2 - (j : ℤ) : ℤ)) : ℚ) rfl (by omega)
  have c2 := SimA_bZ_AW L (-2 - (j : ℤ)) (by omega)
  have c4 := SimA_bQ_AW L (j : ℤ) (j : ℚ) (by norm_num) (by omega)
  simp only [Lay.CW]
  omega

theorem SimA_P_olen (hL : L.ok) {x : ℕ} (hx : x < 32) (hE : Emb P b (comp (.olen x) b))
    (hs : s.halted = false) (hm : MemRel L h s.mem) (hw : s.work + d ≤ h.w) (hpc : s.pc = b) :
    SimA_Post L P O s ({ h with
        olen := h.sc x,
        w := h.w + (L.CW + bitSizeQ (h.sc x)) }) d (b + clen (.olen x)) := by
  obtain ⟨hH, hQ, hR⟩ := hL
  have g0 : P.getD s.pc Instr.halt = .const 35 (-1) :=
    SimA_Emb_at hE 0 (by simp [comp]) (by omega)
  obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_const (O := O) hs g0
  have g1 : P.getD s1.pc Instr.halt = .store 35 (x : ℤ) :=
    SimA_Emb_at hE 1 (by simp [comp]) (by omega)
  obtain ⟨s2, r2, hs2, hp2, hm2, hw2⟩ := SimA_S_store (O := O) (z := -1)
    (v := h.sc x) hs1 g1 (by rw [hm1, SimA_set_eq]; norm_num)
    (by rw [hm1, SimA_set_ne _ _ _ _ (by omega)]; exact hm.1 x hx)
  refine ⟨s2, SimA_Reach_trans r1 r2, hs2,
    by
      rw [hm2, hm1]
      exact SimA_MR_olen ⟨hH, hQ, hR⟩ (SimA_MR_tmp ⟨hH, hQ, hR⟩ hm
        (SimA_Tmp_set (SimA_Tmp_refl _) 35 (by simp) _)) _ _, ?_,
    by simp [clen]; omega⟩
  have b1 := SimA_bZ_lit (x : ℤ) (by omega)
  have b2 := SimA_bZ_lit 35 (by decide)
  have b4 := SimA_bZ_lit (-1) (by decide)
  have b3 := SimA_bQ_lit (-1) (-1) (by norm_num) (by decide)
  have b5 := SimA_bQ_lit (-1) (((-1 : ℤ)) : ℚ) rfl (by decide)
  simp only [Lay.CW]
  omega

end prims

theorem SimA_Emb_cast {P : Program} {b b' : ℕ} {c : List Instr} (h : Emb P b c) (e : b = b') :
    Emb P b' c := e ▸ h

theorem SimA_gen (L : Lay) (hL : L.ok) (O : Oracle) (P : Program) :
    ∀ (f : ℕ) (S : St) (h h' : HS) (b d : ℕ) (s : State),
      exe L O f S h = some h' → Emb P b (comp S b) → b + clen S ≤ L.PL → s.halted = false →
      MemRel L h s.mem → s.work + d ≤ h.w → s.pc = b → SimA_Post L P O s h' d (b + clen S) := by
  intro f
  induction f with
  | zero => intro S h h' b d s he; simp [exe] at he
  | succ f ih =>
  intro S h h' b d s he hE hPL hs hm hw hpc
  cases S with
  | skip =>
    simp only [exe, Option.some.injEq] at he
    subst he
    exact ⟨s, SimA_Reach_refl _ _ _, hs, hm, hw, by simp [clen, hpc]⟩
  | const x q =>
    simp only [exe] at he
    split_ifs at he with hx
    cases he
    exact SimA_P_const hL hx hE hs hm hw hpc
  | add x y z =>
    simp only [exe, arith] at he
    split_ifs at he with hc
    cases he
    exact SimA_P_add hL hc.1 hc.2.1 hc.2.2 hE hs hm hw hpc
  | sub x y z =>
    simp only [exe, arith] at he
    split_ifs at he with hc
    cases he
    exact SimA_P_sub hL hc.1 hc.2.1 hc.2.2 hE hs hm hw hpc
  | mul x y z =>
    simp only [exe, arith] at he
    split_ifs at he with hc
    cases he
    exact SimA_P_mul hL hc.1 hc.2.1 hc.2.2 hE hs hm hw hpc
  | div x y z =>
    simp only [exe, arith] at he
    split_ifs at he with hc
    cases he
    exact SimA_P_div hL hc.1 hc.2.1 hc.2.2 hE hs hm hw hpc
  | floor x y =>
    simp only [exe] at he
    split_ifs at he with hc
    cases he
    exact SimA_P_floor hL hc.1 hc.2 hE hs hm hw hpc
  | ld x o i =>
    simp only [exe] at he
    split_ifs at he with hc
    rcases hix : ixOf (h.sc i) with _ | j <;> simp only [hix, reduceCtorEq] at he
    split_ifs at he with hj
    cases he
    exact SimA_P_ld hL hc.1 hc.2.1 hc.2.2 (SimA_ixOf hix) hj hE hs hm hw hpc
  | st o i x =>
    simp only [exe] at he
    split_ifs at he with hc
    rcases hix : ixOf (h.sc i) with _ | j <;> simp only [hix, reduceCtorEq] at he
    split_ifs at he with hj
    cases he
    exact SimA_P_st hL hc.1 hc.2.1 hc.2.2 (SimA_ixOf hix) hj hE hs hm hw hpc
  | qst i x =>
    simp only [exe] at he
    split_ifs at he with hc
    rcases hix : ixOf (h.sc i) with _ | j <;> simp only [hix, reduceCtorEq] at he
    split_ifs at he with hj
    cases he
    exact SimA_P_qst hL hc.1 hc.2 (SimA_ixOf hix) hj hE hs hm hw hpc
  | rld x i =>
    simp only [exe] at he
    split_ifs at he with hc
    rcases hix : ixOf (h.sc i) with _ | j <;> simp only [hix, reduceCtorEq] at he
    split_ifs at he with hj
    cases he
    exact SimA_P_rld hL hc.1 hc.2 (SimA_ixOf hix) hj hE hs hm hw hpc
  | query l =>
    simp only [exe] at he
    split_ifs at he with hc
    rcases hix : ixOf (h.sc l) with _ | n <;> simp only [hix, reduceCtorEq] at he
    split_ifs at he with hn
    cases he
    exact SimA_P_query hL hc (SimA_ixOf hix) hn hE hs hm hw hpc
  | ost i x =>
    simp only [exe] at he
    split_ifs at he with hc
    rcases hix : ixOf (h.sc i) with _ | j <;> simp only [hix, reduceCtorEq] at he
    split_ifs at he with hj
    cases he
    exact SimA_P_ost hL hc.1 hc.2 (SimA_ixOf hix) hj hE hs hm hw hpc
  | olen x =>
    simp only [exe] at he
    split_ifs at he with hc
    cases he
    exact SimA_P_olen hL hc hE hs hm hw hpc
  | seq S1 S2 =>
    simp only [exe] at he
    obtain ⟨h1, he1, he2⟩ := Option.bind_eq_some_iff.1 he
    have e := SimA_Emb_app (l1 := comp S1 b) (l2 := comp S2 (b + clen S1)) hE
    have e2 : Emb P (b + clen S1) (comp S2 (b + clen S1)) :=
      SimA_Emb_cast e.2 (by rw [SimA_clen])
    simp only [clen] at hPL
    obtain ⟨s1, r1, hs1, hm1, hw1, hp1⟩ := ih S1 h h1 b d s he1 e.1 (by omega) hs hm hw hpc
    obtain ⟨s2, r2, hs2, hm2, hw2, hp2⟩ :=
      ih S2 h1 h' (b + clen S1) d s1 he2 e2 (by omega) hs1 hm1 hw1 hp1
    exact ⟨s2, SimA_Reach_trans r1 r2, hs2, hm2, hw2, by rw [hp2]; simp only [clen]; omega⟩
  | ite x y S1 S2 =>
    have e1 := SimA_Emb_app (l1 := [Instr.jlt (x : ℤ) (y : ℤ) (b + 1 + clen S2 + 3)] ++
      comp S2 (b + 1) ++ jmp (b + 1 + clen S2 + 3 + clen S1))
      (l2 := comp S1 (b + 1 + clen S2 + 3)) hE
    have e2 := SimA_Emb_app e1.1
    have e3 := SimA_Emb_app e2.1
    have eA := e3.1
    have eB : Emb P (b + 1) (comp S2 (b + 1)) := SimA_Emb_cast e3.2 (by simp)
    have eC : Emb P (b + 1 + clen S2) (jmp (b + 1 + clen S2 + 3 + clen S1)) :=
      SimA_Emb_cast e2.2 (by simp [SimA_clen]; omega)
    have eD : Emb P (b + 1 + clen S2 + 3) (comp S1 (b + 1 + clen S2 + 3)) :=
      SimA_Emb_cast e1.2 (by simp [SimA_clen, jmp]; omega)
    simp only [clen] at hPL ⊢
    simp only [exe] at he
    split_ifs at he with hc hlt
    · have g0 : P.getD s.pc Instr.halt = .jlt (x : ℤ) (y : ℤ) (b + 1 + clen S2 + 3) :=
        SimA_Emb_at eA 0 (by simp) (by omega)
      obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_jlt (O := O) hs g0
      rw [hm.1 x hc.1, hm.1 y hc.2, if_pos hlt] at hp1
      rw [hm.1 x hc.1, hm.1 y hc.2] at hw1
      have b1 := SimA_bZ_lit (x : ℤ) (by omega)
      have b2 := SimA_bZ_lit (y : ℤ) (by omega)
      have b3 := SimA_size_PL L (b + 1 + clen S2 + 3) (by omega)
      obtain ⟨s2, r2, hs2, hm2, hw2, hp2⟩ := ih S1 _ h' _ d s1 he eD (by omega) hs1
        (by rw [hm1]; exact hm) (by simp only [Lay.CW]; omega) hp1
      exact ⟨s2, SimA_Reach_trans r1 r2, hs2, hm2, hw2, by rw [hp2]; omega⟩
    · have g0 : P.getD s.pc Instr.halt = .jlt (x : ℤ) (y : ℤ) (b + 1 + clen S2 + 3) :=
        SimA_Emb_at eA 0 (by simp) (by omega)
      obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_jlt (O := O) hs g0
      rw [hm.1 x hc.1, hm.1 y hc.2, if_neg hlt] at hp1
      rw [hm.1 x hc.1, hm.1 y hc.2] at hw1
      have b1 := SimA_bZ_lit (x : ℤ) (by omega)
      have b2 := SimA_bZ_lit (y : ℤ) (by omega)
      have b3 := SimA_size_PL L (b + 1 + clen S2 + 3) (by omega)
      have b4 := SimA_size_PL L (b + 1 + clen S2 + 3 + clen S1) (by omega)
      obtain ⟨s2, r2, hs2, hm2, hw2, hp2⟩ := ih S2 _ h' (b + 1) (d + 60 + Nat.size L.PL) s1 he eB
        (by omega) hs1 (by rw [hm1]; exact hm) (by simp only [Lay.CW]; omega) (by omega)
      obtain ⟨s3, r3, hs3, hp3, hT, hw3⟩ := SimA_jmp (O := O) eC hp2 hs2
      exact ⟨s3, SimA_Reach_trans r1 (SimA_Reach_trans r2 r3), hs3, SimA_MR_tmp hL hm2 hT,
        by omega, by rw [hp3]; omega⟩
  | loop x y S1 =>
    have e1 := SimA_Emb_app (l1 := [Instr.jlt (x : ℤ) (y : ℤ) (b + 4)] ++
      jmp (b + 4 + clen S1 + 3) ++ comp S1 (b + 4)) (l2 := jmp b) hE
    have e2 := SimA_Emb_app e1.1
    have e3 := SimA_Emb_app e2.1
    have eA := e3.1
    have eB : Emb P (b + 1) (jmp (b + 4 + clen S1 + 3)) := SimA_Emb_cast e3.2 (by simp)
    have eC : Emb P (b + 4) (comp S1 (b + 4)) :=
      SimA_Emb_cast e2.2 (by simp [jmp])
    have eD : Emb P (b + 4 + clen S1) (jmp b) :=
      SimA_Emb_cast e1.2 (by simp [SimA_clen, jmp]; omega)
    have hPL' := hPL
    simp only [clen] at hPL ⊢
    have g0 : P.getD s.pc Instr.halt = .jlt (x : ℤ) (y : ℤ) (b + 4) :=
      SimA_Emb_at eA 0 (by simp) (by omega)
    simp only [exe] at he
    split_ifs at he with hc hlt
    · obtain ⟨h2, he1, he2⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_jlt (O := O) hs g0
      rw [hm.1 x hc.1, hm.1 y hc.2, if_pos hlt] at hp1
      rw [hm.1 x hc.1, hm.1 y hc.2] at hw1
      have b1 := SimA_bZ_lit (x : ℤ) (by omega)
      have b2 := SimA_bZ_lit (y : ℤ) (by omega)
      have b3 := SimA_size_PL L (b + 4) (by omega)
      have b4 := SimA_size_PL L b (by omega)
      obtain ⟨s2, r2, hs2, hm2, hw2, hp2⟩ := ih S1 _ h2 (b + 4) (d + 60 + Nat.size L.PL) s1 he1 eC
        (by omega) hs1 (by rw [hm1]; exact hm) (by simp only [Lay.CW]; omega) hp1
      obtain ⟨s3, r3, hs3, hp3, hT, hw3⟩ := SimA_jmp (O := O) eD hp2 hs2
      obtain ⟨s4, r4, hs4, hm4, hw4, hp4⟩ := ih (.loop x y S1) h2 h' b d s3 he2 hE hPL' hs3
        (SimA_MR_tmp hL hm2 hT) (by omega) hp3
      exact ⟨s4, SimA_Reach_trans r1 (SimA_Reach_trans r2 (SimA_Reach_trans r3 r4)), hs4, hm4,
        hw4, by rw [hp4]; simp only [clen]⟩
    · cases he
      obtain ⟨s1, r1, hs1, hp1, hm1, hw1⟩ := SimA_S_jlt (O := O) hs g0
      rw [hm.1 x hc.1, hm.1 y hc.2, if_neg hlt] at hp1
      rw [hm.1 x hc.1, hm.1 y hc.2] at hw1
      have b1 := SimA_bZ_lit (x : ℤ) (by omega)
      have b2 := SimA_bZ_lit (y : ℤ) (by omega)
      have b3 := SimA_size_PL L (b + 4) (by omega)
      have b4 := SimA_size_PL L (b + 4 + clen S1 + 3) (by omega)
      obtain ⟨s3, r3, hs3, hp3, hT, hw3⟩ := SimA_jmp (O := O) eB (by omega) hs1
      refine ⟨s3, SimA_Reach_trans r1 r3, hs3, SimA_MR_tmp hL (by rw [hm1]; exact hm) hT, ?_,
        by rw [hp3]; omega⟩
      simp only [Lay.CW]
      omega

theorem sim (L : Lay) (hL : L.ok) (O : Oracle) (P : Program) :
    ∀ (f : ℕ) (S : St) (h h' : HS) (b : ℕ) (s : State),
      exe L O f S h = some h' → Emb P b (comp S b) → b + clen S ≤ L.PL → RelS L h s →
      s.pc = b → ∃ t s', run P O t s = PMF.pure s' ∧ RelS L h' s' ∧ s'.pc = b + clen S := by
  intro f S h h' b s he hE hPL hR hpc
  obtain ⟨hs, hw, hm⟩ := hR
  obtain ⟨s', ⟨t, ht⟩, hs', hm', hw', hp'⟩ :=
    SimA_gen L hL O P f S h h' b 0 s he hE hPL hs hm (by omega) hpc
  exact ⟨t, s', ht, ⟨hs', by omega, hm'⟩, hp'⟩

end P47



namespace P47
open SantaClausNSW.MaxMin

def Ev (P : Program) (O : Oracle) (s : State) (μ : PMF (List ℚ)) (bd : ℕ) : Prop :=
  ∃ T, ∀ t ≥ T, (run P O t s).map (fun s' => outList s'.mem) = μ ∧
    ∀ s' ∈ (run P O t s).support, s'.halted = true ∧ s'.work ≤ bd

def coinNext (s : State) (i : ℤ) (x : Bool) : State :=
  { s with pc := s.pc + 1, mem := s.mem.set i (if x then 1 else 0), work := s.work + 1 + bitSizeZ i }

def sampleNext (s : State) (i j l : ℤ) (t : ℤ) : State :=
  { s with pc := s.pc + 1, mem := s.mem.set i (t : ℚ),
           work := s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (s.mem j) +
             bitSizeQ (s.mem l) + listBits (readList s.mem ⌊s.mem j⌋ (⌊s.mem l⌋).toNat) + 0) +
             bitSizeZ t,
           samples := s.samples + 1 }

def layOf (n k PL : ℕ) : Lay :=
  { H := n + 42, QB := n + 42 + 16 * (n + k + 8), RB := n + 42 + 16 * (n + k + 8) + (n + k + 8),
    N := n + k + 8, PL := PL }

theorem layOf_ok (n k PL : ℕ) : (layOf n k PL).ok := by
  simp only [Lay.ok, layOf]; omega

def prologue : List Instr :=
  [ .const (-1) 38, .add (-1) (-1) 0, .const (-2) 4, .add (-1) (-1) (-2),
    .const (-3) 0, .add (-4) 0 (-2),
    .jlt (-3) (-4) 8, .jlt (-4) (-1) 16,
    .load (-5) (-3), .const (-6) 16, .mul (-6) (-6) (-3), .add (-6) (-6) (-1),
    .store (-6) (-5), .const (-6) 1, .add (-3) (-3) (-6), .jlt (-3) (-1) 6,
    .const 35 0, .add 32 (-1) 35,
    .add 36 0 1, .const 37 8, .add 36 36 37,
    .const 37 16, .mul 37 37 36, .add 33 32 37, .add 34 33 36,
    .const (-1) 0, .const (-2) 0, .const (-3) 0, .const (-4) 0, .const (-5) 0, .const (-6) 0 ]

def initHS (input : List ℚ) (n : ℕ) (w : ℕ) : HS :=
  { sc := fun j => input.getD j 0,
    ar := fun o i => if o = 0 ∧ i < n + 4 then input.getD i 0 else 0,
    qb := fun _ => 0, rb := fun _ => 0, out := fun _ => 0, olen := 0, w := w }

def coinBody : St := .seq (.st 1 29 31) (.seq (.const 28 1) (.add 29 29 28))

def coinLoop (b : ℕ) : List Instr :=
  [.jlt 29 30 (b + 4)] ++ jmp (b + 5 + clen coinBody + 3) ++ [.coin 31] ++ comp coinBody (b + 5) ++ jmp b

def bitAt {d : ℕ} (r : Fin d → Bool) (j0 i : ℕ) : ℚ :=
  if h : j0 ≤ i ∧ i - j0 < d then (if r ⟨i - j0, h.2⟩ then 1 else 0) else 0

def CoinPost (L : Lay) (h : HS) (j0 m : ℕ) (r : Fin (m - j0) → Bool) (h' : HS) : Prop :=
  h'.sc 29 = (m : ℚ) ∧ (∀ j, j ≠ 28 → j ≠ 29 → j ≠ 31 → h'.sc j = h.sc j) ∧
  (∀ o i, h'.ar o i = if o = 1 ∧ j0 ≤ i ∧ i < m then bitAt r j0 i else h.ar o i) ∧
  h'.qb = h.qb ∧ h'.rb = h.rb ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
  h'.w ≤ h.w + (m - j0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (m : ℚ))

end P47



namespace P47
open SantaClausNSW.MaxMin

theorem GlB_run_zero (P : Program) (O : Oracle) (s : State) : run P O 0 s = PMF.pure s := rfl

theorem GlB_run_succ (P : Program) (O : Oracle) (k : ℕ) (s : State) :
    run P O (k + 1) s = (step P O s).bind (run P O k) := rfl

theorem GlB_run_add (P : Program) (O : Oracle) (a b : ℕ) (s : State) :
    run P O (a + b) s = (run P O a s).bind (run P O b) := by
  induction a generalizing s with
  | zero => simp [GlB_run_zero, PMF.pure_bind]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, GlB_run_succ, GlB_run_succ, PMF.bind_bind]
    congr 1; funext s'; exact ih s'

theorem GlB_run_one (P : Program) (O : Oracle) (s : State) : run P O 1 s = step P O s := by
  rw [GlB_run_succ]; exact PMF.bind_pure _

theorem GlB_step_halted (P : Program) (O : Oracle) (s : State) (h : s.halted = true) :
    step P O s = PMF.pure s := by
  simp [step, stepWith, h]

theorem GlB_run_halted (P : Program) (O : Oracle) (k : ℕ) (s : State) (h : s.halted = true) :
    run P O k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [GlB_run_succ, GlB_step_halted P O s h, PMF.pure_bind, ih]

theorem GlB_bind_congr {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  congr 1; funext a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem GlB_Ev_det_proved {P : Program} {O : Oracle} {s s' : State} {t : ℕ} {μ : PMF (List ℚ)} {bd : ℕ}
    (h : run P O t s = PMF.pure s') (h' : Ev P O s' μ bd) : Ev P O s μ bd := by
  obtain ⟨T, hT⟩ := h'
  refine ⟨t + T, fun t' ht' => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t' = t + u := ⟨t' - t, by omega⟩
  rw [GlB_run_add, h, PMF.pure_bind]
  exact hT u (by omega)

theorem Ev_det {P : Program} {O : Oracle} {s s' : State} {t : ℕ} {μ : PMF (List ℚ)} {bd : ℕ}
    (h : run P O t s = PMF.pure s') (h' : Ev P O s' μ bd) : Ev P O s μ bd :=
  GlB_Ev_det_proved h h'

theorem Ev_halt {P : Program} {O : Oracle} {s : State} {bd : ℕ}
    (hP : P.getD s.pc Instr.halt = Instr.halt) (hs : s.halted = false) (hw : s.work + 1 ≤ bd) :
    Ev P O s (PMF.pure (outList s.mem)) bd := by
  have hstep : step P O s = PMF.pure { s with halted := true, work := s.work + 1 } := by
    simp only [step, stepWith, hs, hP, Bool.false_eq_true, if_false]
  refine ⟨1, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [GlB_run_succ, hstep, PMF.pure_bind, GlB_run_halted _ _ _ _ rfl]
  refine ⟨PMF.pure_map _ _, ?_⟩
  intro s' hs'
  rw [PMF.mem_support_pure_iff] at hs'
  subst hs'
  exact ⟨rfl, hw⟩

theorem GlB_Ev_rand {P : Program} {O : Oracle} {s : State} {bd : ℕ} {α : Type*}
    (p : PMF α) (F : α → State) (hstep : step P O s = p.map F) (S : Finset α)
    (hS : p.support ⊆ ↑S) (ν : α → PMF (List ℚ)) (h : ∀ a ∈ p.support, Ev P O (F a) (ν a) bd) :
    Ev P O s (p.bind ν) bd := by
  classical
  let g : α → ℕ := fun a => if ha : a ∈ p.support then Classical.choose (h a ha) else 0
  have hg : ∀ a ∈ p.support, ∀ t ≥ g a,
      (run P O t (F a)).map (fun s' => outList s'.mem) = ν a ∧
      ∀ s' ∈ (run P O t (F a)).support, s'.halted = true ∧ s'.work ≤ bd := by
    intro a ha t ht
    have := Classical.choose_spec (h a ha)
    simp only [g, dif_pos ha] at ht
    exact this t ht
  have hgS : ∀ a ∈ p.support, g a ≤ ∑ b ∈ S, g b := fun a ha =>
    Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (hS ha)
  refine ⟨1 + ∑ b ∈ S, g b, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [GlB_run_succ, hstep, PMF.bind_map]
  refine ⟨?_, ?_⟩
  · rw [PMF.map_bind]
    apply GlB_bind_congr
    intro a ha
    exact (hg a ha u (by have := hgS a ha; omega)).1
  · intro s' hs'
    rw [PMF.mem_support_bind_iff] at hs'
    obtain ⟨a, ha, hs'⟩ := hs'
    exact (hg a ha u (by have := hgS a ha; omega)).2 s' hs'

theorem Ev_coin {P : Program} {O : Oracle} {s : State} {i : ℤ} {bd : ℕ}
    (hP : P.getD s.pc Instr.halt = Instr.coin i) (hs : s.halted = false)
    (ν : Bool → PMF (List ℚ)) (h : ∀ x : Bool, Ev P O (coinNext s i x) (ν x) bd) :
    Ev P O s ((PMF.uniformOfFintype Bool).bind ν) bd := by
  have hstep : step P O s = (PMF.uniformOfFintype Bool).map (coinNext s i) := by
    simp only [step, stepWith, hs, hP, Bool.false_eq_true, if_false]
    congr 1; funext x
    cases s; simp_all [coinNext]
  exact GlB_Ev_rand _ _ hstep Finset.univ (fun x _ => Finset.mem_coe.2 (Finset.mem_univ x)) ν
    (fun a _ => h a)

theorem GlB_sampleLaw_support (l : List ℚ) :
    (sampleLaw l).support ⊆
      ↑(insert (-1 : ℤ) (Finset.univ.image (fun t : Fin l.length => (t : ℤ)))) := by
  intro x hx
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  by_cases h : (∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ)) = 1 ∧ ∀ q ∈ l, 0 ≤ q
  · rw [sampleLaw, dif_pos h, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact Or.inr ⟨a, ((PMF.mem_support_pure_iff _ _).1 ha).symm⟩
  · rw [sampleLaw, dif_neg h, PMF.support_pure] at hx
    exact Or.inl hx

theorem Ev_sample {P : Program} {O : Oracle} {s : State} {i j l : ℤ} {bd : ℕ}
    (hP : P.getD s.pc Instr.halt = Instr.sample i j l) (hs : s.halted = false)
    (ν : ℤ → PMF (List ℚ))
    (h : ∀ t ∈ (sampleLaw (readList s.mem ⌊s.mem j⌋ (⌊s.mem l⌋).toNat)).support,
      Ev P O (sampleNext s i j l t) (ν t) bd) :
    Ev P O s ((sampleLaw (readList s.mem ⌊s.mem j⌋ (⌊s.mem l⌋).toNat)).bind ν) bd := by
  have hstep : step P O s =
      (sampleLaw (readList s.mem ⌊s.mem j⌋ (⌊s.mem l⌋).toNat)).map (sampleNext s i j l) := by
    simp only [step, stepWith, hs, hP, Bool.false_eq_true, if_false, PMF.map_comp]
    congr 1
    funext t
    cases s; simp_all only [Function.comp, sampleNext]
    simp only [State.mk.injEq, true_and]
    exact ⟨by omega, trivial⟩
  exact GlB_Ev_rand _ _ hstep _ (GlB_sampleLaw_support _) ν h

theorem GlB_step_work (P : Program) (O : Oracle) (s s' : State) (hs : s.halted = false)
    (h : s' ∈ (step P O s).support) : s.work + 1 ≤ s'.work := by
  simp only [step, stepWith, hs, Bool.false_eq_true, if_false] at h
  split at h
  all_goals first
    | (rw [PMF.mem_support_pure_iff] at h; subst h; simp only; omega)
    | (rw [PMF.mem_support_map_iff] at h; obtain ⟨b, _, rfl⟩ := h; simp only; omega)
    | (rw [PMF.mem_support_map_iff] at h; obtain ⟨b, hb, rfl⟩ := h
       rw [PMF.mem_support_map_iff] at hb; obtain ⟨c, _, rfl⟩ := hb; simp only; omega)

theorem GlB_step_mono (P : Program) (O : Oracle) (s s' : State)
    (h : s' ∈ (step P O s).support) : s.work ≤ s'.work ∧ (s.halted = true → s' = s) := by
  cases hs : s.halted
  · exact ⟨by have := GlB_step_work P O s s' hs h; omega, fun h => by simp at h⟩
  · rw [GlB_step_halted P O s hs, PMF.mem_support_pure_iff] at h
    subst h; exact ⟨le_rfl, fun _ => rfl⟩

theorem GlB_run_prog (P : Program) (O : Oracle) (t : ℕ) (s s' : State)
    (h : s' ∈ (run P O t s).support) :
    s.work ≤ s'.work ∧ (s'.halted = true ∨ s.work + t ≤ s'.work) := by
  induction t generalizing s with
  | zero =>
    rw [GlB_run_zero, PMF.mem_support_pure_iff] at h; subst h
    exact ⟨le_rfl, Or.inr (by omega)⟩
  | succ t ih =>
    rw [GlB_run_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih s1 h2
    obtain ⟨m1, m2⟩ := GlB_step_mono P O s s1 h1
    refine ⟨le_trans m1 ih1, ?_⟩
    cases hs : s.halted
    · have := GlB_step_work P O s s1 hs h1
      rcases ih2 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · have e := m2 hs; subst e
      rw [GlB_run_halted P O t s1 hs, PMF.mem_support_pure_iff] at h2
      subst h2; exact Or.inl hs

theorem Ev_final {P : Program} {O : Oracle} {input : List ℚ} {μ : PMF (List ℚ)} {bd : ℕ}
    (h : Ev P O (initState input) μ bd) :
    HaltsWithin P O input bd ∧ ∀ l, outProb P O input bd (fun l' => l' = l) = (μ l).toReal := by
  obtain ⟨T, hT⟩ := h
  set T' := max T (bd + 1) with hT'
  obtain ⟨u, hu⟩ : ∃ u, T' = (bd + 1) + u := ⟨T' - (bd + 1), by omega⟩
  have hrun : run P O T' (initState input) =
      (run P O (bd + 1) (initState input)).bind (run P O u) := by rw [hu, GlB_run_add]
  obtain ⟨hmap, hsupp⟩ := hT T' (by omega)
  have hH : HaltsWithin P O input bd := by
    intro s hs
    have hhalt : s.halted = true := by
      by_contra hne
      have hne' : s.halted = false := by simpa using hne
      obtain ⟨_, h2⟩ := GlB_run_prog P O (bd + 1) _ s hs
      have hw : bd + 1 ≤ s.work := by
        rcases h2 with h2 | h2
        · rw [hne'] at h2; exact absurd h2 (by simp)
        · simpa [initState] using h2
      obtain ⟨s2, hs2⟩ := (run P O u s).support_nonempty
      have hs2' : s2 ∈ (run P O T' (initState input)).support := by
        rw [hrun, PMF.mem_support_bind_iff]; exact ⟨s, hs, hs2⟩
      have := (hsupp s2 hs2').2
      have := (GlB_run_prog P O u s s2 hs2).1
      omega
    refine ⟨hhalt, ?_⟩
    have hs' : s ∈ (run P O T' (initState input)).support := by
      rw [hrun, PMF.mem_support_bind_iff]
      refine ⟨s, hs, ?_⟩
      rw [GlB_run_halted P O u s hhalt, PMF.mem_support_pure_iff]
    exact (hsupp s hs').2
  refine ⟨hH, fun l => ?_⟩
  have heq : run P O T' (initState input) = run P O (bd + 1) (initState input) := by
    rw [hrun]
    conv_rhs => rw [← PMF.bind_pure (run P O (bd + 1) (initState input))]
    apply GlB_bind_congr
    intro s hs
    exact GlB_run_halted P O u s (hH s hs).1
  rw [heq] at hmap
  unfold outProb probOf
  congr 1
  rw [← hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

def GlB_Reach (P : Program) (O : Oracle) (s : State) (Q : State → Prop) : Prop :=
  ∃ t s', run P O t s = PMF.pure s' ∧ Q s'

def GlB_At (s : State) (pc : ℕ) (M : Memory) (w : ℕ) : Prop :=
  s.pc = pc ∧ s.halted = false ∧ s.mem = M ∧ s.work ≤ w

theorem GlB_R_done {P : Program} {O : Oracle} {s : State} {Q : State → Prop} (h : Q s) :
    GlB_Reach P O s Q := ⟨0, s, rfl, h⟩

theorem GlB_R_step {P : Program} {O : Oracle} {s s1 : State} {Q : State → Prop}
    (h : step P O s = PMF.pure s1) (K : GlB_Reach P O s1 Q) : GlB_Reach P O s Q := by
  obtain ⟨t, s', h1, h2⟩ := K
  exact ⟨t + 1, s', by rw [GlB_run_succ, h, PMF.pure_bind, h1], h2⟩

theorem GlB_R_mono {P : Program} {O : Oracle} {s : State} {Q R : State → Prop}
    (h : GlB_Reach P O s Q) (K : ∀ s', Q s' → GlB_Reach P O s' R) : GlB_Reach P O s R := by
  obtain ⟨t, s', h1, h2⟩ := h
  obtain ⟨t2, s'', h3, h4⟩ := K s' h2
  exact ⟨t + t2, s'', by rw [GlB_run_add, h1, PMF.pure_bind, h3], h4⟩

theorem GlB_R_Ev {P : Program} {O : Oracle} {s : State} {μ : PMF (List ℚ)} {bd : ℕ}
    (h : GlB_Reach P O s (fun s' => Ev P O s' μ bd)) : Ev P O s μ bd := by
  obtain ⟨t, s', h1, h2⟩ := h
  exact GlB_Ev_det_proved h1 h2

section At
variable {P : Program} {O : Oracle} {s : State} {pc : ℕ} {M : Memory} {w : ℕ} {Q : State → Prop}

theorem GlB_A_const (hA : GlB_At s pc M w) {i : ℤ} {q : ℚ}
    (hP : P.getD pc Instr.halt = Instr.const i q) {C : ℕ} (hc : bitSizeZ i + bitSizeQ q + 1 ≤ C)
    (K : ∀ s', GlB_At s' (pc + 1) (M.set i q) (w + C) → GlB_Reach P O s' Q) :
    GlB_Reach P O s Q := by
  obtain ⟨hpc, hh, hm, hw⟩ := hA
  subst hpc hm
  have hstep : step P O s = PMF.pure
      { s with
        pc := s.pc + 1
        mem := s.mem.set i q
        work := s.work + 1 + (bitSizeZ i + bitSizeQ q) } := by
    simp only [step, stepWith, hh, hP, Bool.false_eq_true, if_false]
    try (cases s; simp_all)
  exact GlB_R_step hstep (K _ ⟨rfl, hh, rfl, by simp only; omega⟩)

theorem GlB_A_add (hA : GlB_At s pc M w) {i j l : ℤ} {a b : ℕ}
    (hP : P.getD pc Instr.halt = Instr.add i j l) (ha : M j = (a : ℚ)) (hb : M l = (b : ℚ)) {C : ℕ}
    (hc : bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (a : ℚ) + bitSizeQ (b : ℚ) +
      bitSizeQ ((a + b : ℕ) : ℚ) + 1 ≤ C)
    (K : ∀ s', GlB_At s' (pc + 1) (M.set i ((a + b : ℕ) : ℚ)) (w + C) → GlB_Reach P O s' Q) :
    GlB_Reach P O s Q := by
  obtain ⟨hpc, hh, hm, hw⟩ := hA
  subst hpc hm
  have hstep : step P O s = PMF.pure
      { s with
        pc := s.pc + 1
        mem := s.mem.set i ((a + b : ℕ) : ℚ)
        work := s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (a : ℚ) +
          bitSizeQ (b : ℚ) + bitSizeQ ((a + b : ℕ) : ℚ)) } := by
    simp only [step, stepWith, hh, hP, Bool.false_eq_true, if_false, ha, hb, Nat.cast_add]
    try (cases s; simp_all)
  exact GlB_R_step hstep (K _ ⟨rfl, hh, rfl, by simp only; omega⟩)

theorem GlB_A_mul (hA : GlB_At s pc M w) {i j l : ℤ} {a b : ℕ}
    (hP : P.getD pc Instr.halt = Instr.mul i j l) (ha : M j = (a : ℚ)) (hb : M l = (b : ℚ)) {C : ℕ}
    (hc : bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (a : ℚ) + bitSizeQ (b : ℚ) +
      bitSizeQ ((a * b : ℕ) : ℚ) + 1 ≤ C)
    (K : ∀ s', GlB_At s' (pc + 1) (M.set i ((a * b : ℕ) : ℚ)) (w + C) → GlB_Reach P O s' Q) :
    GlB_Reach P O s Q := by
  obtain ⟨hpc, hh, hm, hw⟩ := hA
  subst hpc hm
  have hstep : step P O s = PMF.pure
      { s with
        pc := s.pc + 1
        mem := s.mem.set i ((a * b : ℕ) : ℚ)
        work := s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (a : ℚ) +
          bitSizeQ (b : ℚ) + bitSizeQ ((a * b : ℕ) : ℚ)) } := by
    simp only [step, stepWith, hh, hP, Bool.false_eq_true, if_false, ha, hb, Nat.cast_mul]
    try (cases s; simp_all)
  exact GlB_R_step hstep (K _ ⟨rfl, hh, rfl, by simp only; omega⟩)

theorem GlB_A_load (hA : GlB_At s pc M w) {i j : ℤ} {a : ℕ} {v : ℚ}
    (hP : P.getD pc Instr.halt = Instr.load i j) (ha : M j = (a : ℚ)) (hv : M (a : ℤ) = v) {C : ℕ}
    (hc : bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeZ (a : ℤ) + bitSizeQ v + 1 ≤ C)
    (K : ∀ s', GlB_At s' (pc + 1) (M.set i v) (w + C) → GlB_Reach P O s' Q) :
    GlB_Reach P O s Q := by
  obtain ⟨hpc, hh, hm, hw⟩ := hA
  subst hpc hm
  have hf : ⌊s.mem j⌋ = (a : ℤ) := by rw [ha]; exact Int.floor_natCast a
  have hstep : step P O s = PMF.pure
      { s with
        pc := s.pc + 1
        mem := s.mem.set i v
        work := s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeZ (a : ℤ) +
          bitSizeQ v) } := by
    simp only [step, stepWith, hh, hP, Bool.false_eq_true, if_false, hf, hv, ha]
    try (cases s; simp_all)
  exact GlB_R_step hstep (K _ ⟨rfl, hh, rfl, by simp only; omega⟩)

theorem GlB_A_store (hA : GlB_At s pc M w) {i j : ℤ} {a : ℕ} {v : ℚ}
    (hP : P.getD pc Instr.halt = Instr.store i j) (ha : M i = (a : ℚ)) (hv : M j = v) {C : ℕ}
    (hc : bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeZ (a : ℤ) + bitSizeQ v + 1 ≤ C)
    (K : ∀ s', GlB_At s' (pc + 1) (M.set (a : ℤ) v) (w + C) → GlB_Reach P O s' Q) :
    GlB_Reach P O s Q := by
  obtain ⟨hpc, hh, hm, hw⟩ := hA
  subst hpc hm
  have hf : ⌊s.mem i⌋ = (a : ℤ) := by rw [ha]; exact Int.floor_natCast a
  have hstep : step P O s = PMF.pure
      { s with
        pc := s.pc + 1
        mem := s.mem.set (a : ℤ) v
        work := s.work + 1 + (bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeZ (a : ℤ) +
          bitSizeQ v) } := by
    simp only [step, stepWith, hh, hP, Bool.false_eq_true, if_false, hf, hv, ha]
    try (cases s; simp_all)
  exact GlB_R_step hstep (K _ ⟨rfl, hh, rfl, by simp only; omega⟩)

theorem GlB_A_jlt (hA : GlB_At s pc M w) {i j : ℤ} {a b : ℕ} {t : ℕ}
    (hP : P.getD pc Instr.halt = Instr.jlt i j t) (ha : M i = (a : ℚ)) (hb : M j = (b : ℚ)) {C : ℕ}
    (hc : bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeQ (b : ℚ) + Nat.size t + 1 ≤ C)
    (K : ∀ s', GlB_At s' (if a < b then t else pc + 1) M (w + C) → GlB_Reach P O s' Q) :
    GlB_Reach P O s Q := by
  obtain ⟨hpc, hh, hm, hw⟩ := hA
  subst hpc hm
  have hstep : step P O s = PMF.pure
      { s with
        pc := if a < b then t else s.pc + 1
        work := s.work + 1 + bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeQ (b : ℚ) +
          Nat.size t } := by
    simp only [step, stepWith, hh, hP, Bool.false_eq_true, if_false, ha, hb, Nat.cast_lt]
    try (cases s; simp_all)
  exact GlB_R_step hstep (K _ ⟨rfl, hh, rfl, by simp only; omega⟩)

end At

theorem GlB_bQ_nat (x : ℕ) : bitSizeQ (x : ℚ) = Nat.size x + 1 := by
  simp [bitSizeQ, Nat.size_one]

theorem GlB_bZ_nat (x : ℕ) : bitSizeZ (x : ℤ) = Nat.size x := by
  simp [bitSizeZ]

theorem GlB_bZ_lit (a : ℤ) (h : a.natAbs < 64) : bitSizeZ a ≤ 6 :=
  Nat.size_le.2 (by simpa using h)

theorem GlB_size_le_of_lt {x t : ℕ} (h : x < 2 ^ t) : Nat.size x ≤ t := Nat.size_le.2 h

theorem GlB_bQ_mono {x y : ℕ} (h : x ≤ y) : bitSizeQ (x : ℚ) ≤ bitSizeQ (y : ℚ) := by
  rw [GlB_bQ_nat, GlB_bQ_nat]; have := Nat.size_le_size h; omega

theorem GlB_bQ_zero : bitSizeQ 0 = 1 := by simp [bitSizeQ, Nat.size_one]
theorem GlB_bQ_one : bitSizeQ 1 = 2 := by simp [bitSizeQ, Nat.size_one]

theorem GlB_MemRel_tmp {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m)
    {a : ℤ} (ha : a = 35 ∨ a = 36 ∨ a = 37) (v : ℚ) : MemRel L h (m.set a v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hL1, hL2, hL3⟩ := hL
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o ho i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩ <;> simp only [Memory.set]
  · rw [if_neg (by omega)]; exact h1 j hj
  · rw [if_neg (by omega)]; exact h2
  · rw [if_neg (by omega)]; exact h3
  · rw [if_neg (by omega)]; exact h4
  · rw [if_neg (by omega)]; exact h5 o ho i hi
  · rw [if_neg (by omega)]; exact h6 t ht
  · rw [if_neg (by omega)]; exact h7 t ht
  · rw [if_neg (by omega)]; exact h8
  · rw [if_neg (by omega)]; exact h9 t ht

theorem GlB_MemRel_sc {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m)
    {j : ℕ} (hj : j < 32) (v : ℚ) :
    MemRel L { h with sc := upd h.sc j v } (m.set (j : ℤ) v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  obtain ⟨hL1, hL2, hL3⟩ := hL
  refine ⟨fun j' hj' => ?_, ?_, ?_, ?_, fun o ho i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩ <;> simp only [Memory.set, upd]
  · by_cases e : j' = j
    · subst e; simp
    · rw [if_neg (by omega), if_neg e]; exact h1 j' hj'
  · rw [if_neg (by omega)]; exact h2
  · rw [if_neg (by omega)]; exact h3
  · rw [if_neg (by omega)]; exact h4
  · rw [if_neg (by omega)]; exact h5 o ho i hi
  · rw [if_neg (by omega)]; exact h6 t ht
  · rw [if_neg (by omega)]; exact h7 t ht
  · rw [if_neg (by omega)]; exact h8
  · rw [if_neg (by omega)]; exact h9 t ht

theorem GlB_Ev_sim (L : Lay) (hL : L.ok) {O : Oracle} {P : Program} {f : ℕ} {S : St} {h h' : HS}
    {b : ℕ} {s : State} {μ : PMF (List ℚ)} {bd : ℕ}
    (he : exe L O f S h = some h') (hP : Emb P b (comp S b)) (hPL : b + clen S ≤ L.PL)
    (hs : RelS L h s) (hpc : s.pc = b)
    (hk : ∀ s', RelS L h' s' → s'.pc = b + clen S → Ev P O s' μ bd) : Ev P O s μ bd := by
  obtain ⟨t, s', h1, h2, h3⟩ := sim L hL O P f S h h' b s he hP hPL hs hpc
  exact GlB_Ev_det_proved h1 (hk s' h2 h3)

theorem GlB_coinLoop_len (b : ℕ) : (coinLoop b).length = 16 := by
  simp [coinLoop, jmp, comp, coinBody, clen]

theorem GlB_ixOf_nat (j : ℕ) : ixOf (j : ℚ) = some j := by
  simp [ixOf]

theorem GlB_exe_coinBody (L : Lay) (O : Oracle) (h : HS) (j0 : ℕ) (hj : h.sc 29 = (j0 : ℚ))
    (hjN : j0 < L.N) :
    exe L O 3 coinBody h = some
      { h with
        ar := upd2 h.ar 1 j0 (h.sc 31)
        sc := upd (upd h.sc 28 1) 29 ((j0 : ℚ) + 1)
        w := h.w + (L.CW + bitSizeQ (h.sc 31)) + (20 + bitSizeQ 1) +
          (20 + bitSizeQ (j0 : ℚ) + bitSizeQ 1 + bitSizeQ ((j0 : ℚ) + 1)) } := by
  simp [exe, coinBody, arith, hj, GlB_ixOf_nat, hjN, upd]

theorem GlB_unif_cons (d : ℕ) :
    PMF.uniformOfFintype (Fin (d + 1) → Bool) =
      (PMF.uniformOfFintype Bool).bind
        (fun x => (PMF.uniformOfFintype (Fin d → Bool)).map (Fin.cons x)) := by
  ext r
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have key : ∀ x : Bool, ((PMF.uniformOfFintype (Fin d → Bool)).map (Fin.cons x)) r =
      if r 0 = x then ((2 : ENNReal) ^ d)⁻¹ else 0 := by
    intro x
    rw [PMF.map_apply, tsum_eq_single (Fin.tail r)]
    · by_cases hx : r 0 = x
      · rw [if_pos hx, if_pos]
        · simp
        · subst hx; exact (Fin.cons_self_tail r).symm
      · rw [if_neg hx, if_neg]
        intro e; apply hx; rw [e]; simp
    · intro a ha
      rw [if_neg]
      intro e; apply ha; rw [e]; simp
  rw [key true, key false]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  have h2 : ((2 : ℕ) : ENNReal) ^ (d + 1) = 2 * 2 ^ d := by push_cast; ring
  rcases Bool.eq_false_or_eq_true (r 0) with h | h <;> simp only [h, if_true, if_false,
    Bool.true_eq_false, Bool.false_eq_true, mul_zero, add_zero, zero_add, Nat.cast_pow, h2] <;>
    (rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; push_cast; ring)

theorem GlB_bitAt_self {d : ℕ} (x : Bool) (r : Fin d → Bool) (j0 : ℕ) :
    bitAt (Fin.cons x r : Fin (d + 1) → Bool) j0 j0 = if x then 1 else 0 := by
  unfold bitAt
  rw [dif_pos ⟨le_rfl, by omega⟩]
  simp

theorem GlB_bitAt_succ {d : ℕ} (x : Bool) (r : Fin d → Bool) (j0 i : ℕ) (hi : j0 < i) :
    bitAt (Fin.cons x r : Fin (d + 1) → Bool) j0 i = bitAt r (j0 + 1) i := by
  unfold bitAt
  by_cases h : i - (j0 + 1) < d
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, h⟩]
    have : (⟨i - j0, by omega⟩ : Fin (d + 1)) = Fin.succ ⟨i - (j0 + 1), h⟩ := by
      ext; simp; omega
    rw [this, Fin.cons_succ]
  · rw [dif_neg (by omega), dif_neg (by omega)]

def GlB_CP (L : Lay) (h : HS) (j0 m d : ℕ) (r : Fin d → Bool) (h' : HS) : Prop :=
  h'.sc 29 = (m : ℚ) ∧ (∀ j, j ≠ 28 → j ≠ 29 → j ≠ 31 → h'.sc j = h.sc j) ∧
  (∀ o i, h'.ar o i = if o = 1 ∧ j0 ≤ i ∧ i < m then bitAt r j0 i else h.ar o i) ∧
  h'.qb = h.qb ∧ h'.rb = h.rb ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
  h'.w ≤ h.w + (d + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (m : ℚ))

theorem GlB_cl {P : Program} {b : ℕ} (hP : Emb P b (coinLoop b)) (j : ℕ) (hj : j < 16) :
    P.getD (b + j) Instr.halt = (coinLoop b).getD j Instr.halt :=
  hP j (by rw [GlB_coinLoop_len]; exact hj)

theorem GlB_cl_instrs {P : Program} {b : ℕ} (hP : Emb P b (coinLoop b)) :
    P.getD b Instr.halt = Instr.jlt 29 30 (b + 4) ∧
    P.getD (b + 1) Instr.halt = Instr.const 35 0 ∧
    P.getD (b + 2) Instr.halt = Instr.const 36 1 ∧
    P.getD (b + 3) Instr.halt = Instr.jlt 35 36 (b + 16) ∧
    P.getD (b + 4) Instr.halt = Instr.coin 31 ∧
    P.getD (b + 13) Instr.halt = Instr.const 35 0 ∧
    P.getD (b + 14) Instr.halt = Instr.const 36 1 ∧
    P.getD (b + 15) Instr.halt = Instr.jlt 35 36 b ∧
    Emb P (b + 5) (comp coinBody (b + 5)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [coinLoop, jmp] using GlB_cl hP 0 (by norm_num)
  · simpa [coinLoop, jmp] using GlB_cl hP 1 (by norm_num)
  · simpa [coinLoop, jmp] using GlB_cl hP 2 (by norm_num)
  · simpa [coinLoop, jmp, coinBody, clen] using GlB_cl hP 3 (by norm_num)
  · simpa [coinLoop, jmp] using GlB_cl hP 4 (by norm_num)
  · simpa [coinLoop, jmp, coinBody, comp] using GlB_cl hP 13 (by norm_num)
  · simpa [coinLoop, jmp, coinBody, comp] using GlB_cl hP 14 (by norm_num)
  · simpa [coinLoop, jmp, coinBody, comp] using GlB_cl hP 15 (by norm_num)
  · intro j hj
    have hj' : j < 8 := by simpa [coinBody, comp] using hj
    have := GlB_cl hP (5 + j) (by omega)
    rw [show b + 5 + j = b + (5 + j) by omega, this]
    interval_cases j <;> simp [coinLoop, jmp, coinBody, comp, clen]

theorem GlB_size_le_AW (L : Lay) {x : ℕ} (hx : x ≤ L.RB + L.N + 64) : Nat.size x ≤ L.AW :=
  Nat.size_le_size hx

set_option maxHeartbeats 1000000 in
theorem GlB_coin_aux (L : Lay) (hL : L.ok) {O : Oracle} {P : Program} {b : ℕ}
    (hP : Emb P b (coinLoop b)) (hPL : b + 16 ≤ L.PL) (m : ℕ) (hmN : m ≤ L.N) (bd : ℕ) :
    ∀ (d j0 : ℕ) (h : HS) (s : State), RelS L h s → s.pc = b → h.sc 29 = (j0 : ℚ) →
      h.sc 30 = (m : ℚ) → j0 + d = m → ∀ ν : (Fin d → Bool) → PMF (List ℚ),
      (∀ r h', GlB_CP L h j0 m d r h' → ∀ s', RelS L h' s' → s'.pc = b + 16 →
        Ev P O s' (ν r) bd) →
      Ev P O s ((PMF.uniformOfFintype (Fin d → Bool)).bind ν) bd := by
  obtain ⟨hP0, hP1, hP2, hP3, hP4, hP13, hP14, hP15, hEmb⟩ := GlB_cl_instrs hP
  have hQ0 := GlB_bQ_zero
  have hQ1 := GlB_bQ_one
  have hz29 := GlB_bZ_lit 29 (by decide)
  have hz30 := GlB_bZ_lit 30 (by decide)
  have hz31 := GlB_bZ_lit 31 (by decide)
  have hz35 := GlB_bZ_lit 35 (by decide)
  have hz36 := GlB_bZ_lit 36 (by decide)
  have hsb : Nat.size b ≤ Nat.size L.PL := Nat.size_le_size (by omega)
  have hsb4 : Nat.size (b + 4) ≤ Nat.size L.PL := Nat.size_le_size (by omega)
  have hsb16 : Nat.size (b + 16) ≤ Nat.size L.PL := Nat.size_le_size (by omega)
  have hQm : bitSizeQ (m : ℚ) ≤ L.AW + 1 := by
    rw [GlB_bQ_nat]; have := GlB_size_le_AW L (x := m) (by omega); omega
  have hCW : L.CW = 200 + 20 * L.AW + 2 * Nat.size L.PL := rfl
  intro d
  induction d with
  | zero =>
    intro j0 h s hs hpc hj hm hjm ν hk
    have hν : (PMF.uniformOfFintype (Fin 0 → Bool)).bind ν = ν Fin.elim0 := by
      rw [GlB_bind_congr _ ν (fun _ => ν Fin.elim0)
        (fun r _ => by rw [Subsingleton.elim r Fin.elim0])]
      exact PMF.bind_const _ _
    rw [hν]
    obtain ⟨hh, hw, hmr⟩ := hs
    have h29 : s.mem 29 = (j0 : ℚ) := by have := hmr.1 29 (by norm_num); simpa [hj] using this
    have h30 : s.mem 30 = (m : ℚ) := by have := hmr.1 30 (by norm_num); simpa [hm] using this
    apply GlB_R_Ev
    refine GlB_A_jlt ⟨hpc, hh, rfl, le_rfl⟩ hP0 h29 h30 le_rfl (fun s1 hs1 => ?_)
    rw [if_neg (by omega)] at hs1
    refine GlB_A_const hs1 hP1 le_rfl (fun s2 hs2 => ?_)
    refine GlB_A_const hs2 (by rw [show b + 1 + 1 = b + 2 by omega]; exact hP2) le_rfl
      (fun s3 hs3 => ?_)
    refine GlB_A_jlt (a := 0) (b := 1) hs3 (by rw [show b + 1 + 1 + 1 = b + 3 by omega]; exact hP3)
      (by simp [Memory.set]) (by simp [Memory.set]) le_rfl (fun s4 hs4 => ?_)
    rw [if_pos (by norm_num)] at hs4
    apply GlB_R_done
    obtain ⟨hpc4, hh4, hm4, hw4⟩ := hs4
    refine hk Fin.elim0 { h with w := max h.w s4.work } ?_ s4
      ⟨hh4, le_max_right _ _, hm4 ▸ GlB_MemRel_tmp hL (GlB_MemRel_tmp hL hmr (by omega) _)
        (by omega) _⟩ hpc4
    refine ⟨by rw [show j0 = m by omega] at hj; exact hj, fun _ _ _ _ => rfl, fun o i => ?_, rfl, rfl,
      rfl, rfl, ?_⟩
    · rw [if_neg (by omega)]
    · simp only
      have hQj : bitSizeQ (j0 : ℚ) ≤ L.AW + 1 := by
        rw [GlB_bQ_nat]; have := GlB_size_le_AW L (x := j0) (by omega); omega
      apply max_le (by omega)
      simp only [Nat.cast_zero, Nat.cast_one] at hw4
      omega
  | succ d ih =>
    intro j0 h s hs hpc hj hm hjm ν hk
    rw [GlB_unif_cons, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    obtain ⟨hh, hw, hmr⟩ := hs
    have h29 : s.mem 29 = (j0 : ℚ) := by have := hmr.1 29 (by norm_num); simpa [hj] using this
    have h30 : s.mem 30 = (m : ℚ) := by have := hmr.1 30 (by norm_num); simpa [hm] using this
    have hQj : bitSizeQ (j0 : ℚ) ≤ bitSizeQ (m : ℚ) := GlB_bQ_mono (by omega)
    have hQj1 : bitSizeQ ((j0 : ℚ) + 1) ≤ bitSizeQ (m : ℚ) := by
      have := GlB_bQ_mono (x := j0 + 1) (y := m) (by omega); simpa using this
    apply GlB_R_Ev
    refine GlB_A_jlt ⟨hpc, hh, rfl, le_rfl⟩ hP0 h29 h30 le_rfl (fun s1 hs1 => ?_)
    rw [if_pos (by omega)] at hs1
    apply GlB_R_done
    obtain ⟨hpc1, hh1, hm1, hw1⟩ := hs1
    apply Ev_coin (i := 31) (by rw [hpc1]; exact hP4) hh1
    intro x
    set xv : ℚ := if x then 1 else 0 with hxv
    have hQx : bitSizeQ xv ≤ 2 := by rw [hxv]; split_ifs <;> omega
    let h2 : HS := { h with sc := upd h.sc 31 xv, w := max h.w (coinNext s1 31 x).work }
    have hrel2 : RelS L h2 (coinNext s1 31 x) := by
      refine ⟨hh1, le_max_right _ _, ?_⟩
      have := GlB_MemRel_sc hL hmr (j := 31) (by norm_num) xv
      have e : (coinNext s1 31 x).mem = s.mem.set ((31 : ℕ) : ℤ) xv := by simp [coinNext, hm1, xv]
      rw [e]; exact this
    have hj2 : h2.sc 29 = (j0 : ℚ) := by simp [h2, upd, hj]
    have hx31 : h2.sc 31 = xv := by simp [h2, upd]
    obtain ⟨h3, hex3, h3sc, h3ar, h3qb, h3rb, h3out, h3olen, h3w⟩ : ∃ h3 : HS,
        exe L O 3 coinBody h2 = some h3 ∧ h3.sc = upd (upd h2.sc 28 1) 29 ((j0 : ℚ) + 1) ∧
        h3.ar = upd2 h2.ar 1 j0 (h2.sc 31) ∧ h3.qb = h.qb ∧ h3.rb = h.rb ∧ h3.out = h.out ∧
        h3.olen = h.olen ∧ h3.w = h2.w + (L.CW + bitSizeQ (h2.sc 31)) + (20 + bitSizeQ 1) +
          (20 + bitSizeQ (j0 : ℚ) + bitSizeQ 1 + bitSizeQ ((j0 : ℚ) + 1)) :=
      ⟨_, GlB_exe_coinBody L O h2 j0 hj2 (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply GlB_Ev_sim L hL (f := 3) hex3 hEmb
      (by simp [coinBody, clen]; omega) hrel2 (by simp [coinNext, hpc1])
    intro s3 hrel3 hpc3
    obtain ⟨hh3, hw3, hm3⟩ := hrel3
    have hpc3' : s3.pc = b + 13 := by rw [hpc3]; simp [coinBody, clen]
    apply GlB_R_Ev
    refine GlB_A_const ⟨hpc3', hh3, rfl, le_rfl⟩ hP13 le_rfl (fun s4 hs4 => ?_)
    refine GlB_A_const hs4 (by rw [show b + 13 + 1 = b + 14 by omega]; exact hP14) le_rfl
      (fun s5 hs5 => ?_)
    refine GlB_A_jlt (a := 0) (b := 1) hs5
      (by rw [show b + 13 + 1 + 1 = b + 15 by omega]; exact hP15)
      (by simp [Memory.set]) (by simp [Memory.set]) le_rfl (fun s6 hs6 => ?_)
    rw [if_pos (by norm_num)] at hs6
    apply GlB_R_done
    obtain ⟨hpc6, hh6, hm6, hw6⟩ := hs6
    simp only [Nat.cast_zero, Nat.cast_one] at hw6
    have h2w : h2.w = max h.w (s1.work + 1 + bitSizeZ 31) := rfl
    have h2sc31 : h2.sc 31 = xv := hx31
    rw [h2sc31] at h3w
    set W := 4 * L.CW + 200 + 2 * bitSizeQ (m : ℚ) with hWdef
    have hA : h3.w + ((bitSizeZ 35 + bitSizeQ 0 + 1) + (bitSizeZ 36 + bitSizeQ 1 + 1) +
        (bitSizeZ 35 + bitSizeZ 36 + bitSizeQ 0 + bitSizeQ 1 + Nat.size b + 1)) ≤ h.w + W := by
      have : max h.w (s1.work + 1 + bitSizeZ 31) ≤ h.w + (bitSizeZ 29 + bitSizeZ 30 +
          bitSizeQ (j0 : ℚ) + bitSizeQ (m : ℚ) + Nat.size (b + 4) + 1) + 1 + bitSizeZ 31 :=
        max_le (by omega) (by omega)
      rw [h3w, h2w]
      omega
    let h4 : HS := { h3 with w := max h3.w s6.work }
    have h4w : h4.w ≤ h.w + W := max_le (by omega) (by omega)
    refine ih (j0 + 1) h4 s6 ⟨hh6, le_max_right _ _, ?_⟩ hpc6 ?_ ?_ (by omega)
      (fun r => ν (Fin.cons x r)) ?_
    · rw [hm6]; exact GlB_MemRel_tmp hL (GlB_MemRel_tmp hL hm3 (by omega) _) (by omega) _
    · show h3.sc 29 = _
      rw [h3sc]; simp [upd]
    · show h3.sc 30 = _
      rw [h3sc]; simp [upd, h2, hm]
    · intro r h' hcp s' hrel' hpc'
      refine hk (Fin.cons x r) h' ?_ s' hrel' hpc'
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcp
      refine ⟨c1, fun j e28 e29 e31 => ?_, fun o i => ?_, c4.trans h3qb, c5.trans h3rb,
        c6.trans h3out, c7.trans h3olen, ?_⟩
      · rw [c2 j e28 e29 e31]
        show h3.sc j = _
        rw [h3sc]; simp [upd, h2, e28, e29, e31]
      · rw [c3 o i]
        show (if o = 1 ∧ j0 + 1 ≤ i ∧ i < m then bitAt r (j0 + 1) i else h3.ar o i) = _
        rw [h3ar]
        by_cases ho : o = 1
        · subst ho
          by_cases hi : i = j0
          · subst hi
            rw [if_neg (by omega), if_pos ⟨rfl, le_rfl, by omega⟩, GlB_bitAt_self]
            simp [upd2, hx31, xv]
          · by_cases hi2 : j0 < i ∧ i < m
            · rw [if_pos ⟨rfl, by omega, hi2.2⟩, if_pos ⟨rfl, by omega, hi2.2⟩,
                GlB_bitAt_succ x r j0 i hi2.1]
            · rw [if_neg (by omega), if_neg (by omega)]
              simp [upd2, hi, h2]
        · rw [if_neg (by omega), if_neg (by omega)]
          simp [upd2, ho, h2]
      · have e : (d + 1 + 1) * W = (d + 1) * W + W := by ring
        rw [e]
        have : h'.w ≤ h4.w + (d + 1) * W := c8
        omega

theorem coinLoop_ev (L : Lay) (hL : L.ok) {O : Oracle} {P : Program} {b : ℕ}
    (hP : Emb P b (coinLoop b)) (hPL : b + (coinLoop b).length ≤ L.PL)
    {h : HS} {s : State} (hs : RelS L h s) (hpc : s.pc = b) (j0 m : ℕ)
    (hj : h.sc 29 = (j0 : ℚ)) (hm : h.sc 30 = (m : ℚ)) (hjm : j0 ≤ m) (hmN : m ≤ L.N)
    (ν : (Fin (m - j0) → Bool) → PMF (List ℚ)) (bd : ℕ)
    (hk : ∀ r : Fin (m - j0) → Bool, ∀ h', CoinPost L h j0 m r h' → ∀ s', RelS L h' s' →
      s'.pc = b + (coinLoop b).length → Ev P O s' (ν r) bd) :
    Ev P O s ((PMF.uniformOfFintype (Fin (m - j0) → Bool)).bind ν) bd := by
  rw [GlB_coinLoop_len] at hPL hk
  exact GlB_coin_aux L hL hP hPL m hmN bd (m - j0) j0 h s hs hpc hj hm (by omega) ν
    (fun r h' hcp s' hr hp => hk r h' hcp s' hr hp)

theorem GlB_set_ne {m : Memory} {i a : ℤ} {v : ℚ} (h : a ≠ i) : m.set i v a = m a := if_neg h
theorem GlB_set_same {m : Memory} {i a : ℤ} {v : ℚ} (h : a = i) : m.set i v a = v := if_pos h

theorem GlB_pro_at {P : Program} (hP : Emb P 0 prologue) (j : ℕ) (hj : j < 31) :
    P.getD j Instr.halt = prologue.getD j Instr.halt := by
  have := hP j (by simpa [prologue] using hj)
  simpa using this

theorem GlB_cC {X B : ℕ} (hB : Nat.size X + 1 ≤ B) {i : ℤ} (hi : i.natAbs < 64) {q : ℚ} {a : ℕ}
    (hq : q = (a : ℚ)) (ha : a ≤ X) : bitSizeZ i + bitSizeQ q + 1 ≤ 3 * B + 20 := by
  have := GlB_bZ_lit i hi
  rw [hq, GlB_bQ_nat]; have := Nat.size_le_size ha; omega

theorem GlB_cA {X B : ℕ} (hB : Nat.size X + 1 ≤ B) {i j l : ℤ} (hi : i.natAbs < 64)
    (hj : j.natAbs < 64) (hl : l.natAbs < 64) {a b c : ℕ} (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) :
    bitSizeZ i + bitSizeZ j + bitSizeZ l + bitSizeQ (a : ℚ) + bitSizeQ (b : ℚ) +
      bitSizeQ (c : ℚ) + 1 ≤ 3 * B + 20 := by
  have := GlB_bZ_lit i hi; have := GlB_bZ_lit j hj; have := GlB_bZ_lit l hl
  rw [GlB_bQ_nat, GlB_bQ_nat, GlB_bQ_nat]
  have := Nat.size_le_size ha; have := Nat.size_le_size hb; have := Nat.size_le_size hc; omega

theorem GlB_cLS {X B : ℕ} (hB : Nat.size X + 1 ≤ B) {i j : ℤ} (hi : i.natAbs < 64)
    (hj : j.natAbs < 64) {a : ℕ} (ha : a ≤ X) {v : ℚ} (hv : bitSizeQ v ≤ B) :
    bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeZ (a : ℤ) + bitSizeQ v + 1 ≤
      3 * B + 20 := by
  have := GlB_bZ_lit i hi; have := GlB_bZ_lit j hj
  rw [GlB_bQ_nat, GlB_bZ_nat]
  have := Nat.size_le_size ha; omega

theorem GlB_cJ {X B : ℕ} (hB : Nat.size X + 1 ≤ B) {i j : ℤ} (hi : i.natAbs < 64)
    (hj : j.natAbs < 64) {a b t : ℕ} (ha : a ≤ X) (hb : b ≤ X) (ht : t < 64) :
    bitSizeZ i + bitSizeZ j + bitSizeQ (a : ℚ) + bitSizeQ (b : ℚ) + Nat.size t + 1 ≤
      3 * B + 20 := by
  have := GlB_bZ_lit i hi; have := GlB_bZ_lit j hj
  have : Nat.size t ≤ 6 := Nat.size_le.2 (by omega)
  rw [GlB_bQ_nat, GlB_bQ_nat]
  have := Nat.size_le_size ha; have := Nat.size_le_size hb; omega

theorem GlB_bQ_input (input : List ℚ) (j : ℕ) (hne : 1 ≤ input.length) :
    bitSizeQ (input.getD j 0) ≤ listBits input := by
  unfold listBits
  by_cases hj : j < input.length
  · rw [List.getD_eq_getElem _ _ hj]
    have : bitSizeQ input[j] ∈ input.map bitSizeQ := List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩
    have := List.le_sum_of_mem this
    omega
  · rw [List.getD_eq_default _ _ (by omega), GlB_bQ_zero]; omega

def GlB_Inv (input : List ℚ) (n j : ℕ) (m : Memory) : Prop :=
  m (-1) = ((n + 42 : ℕ) : ℚ) ∧ m (-2) = ((4 : ℕ) : ℚ) ∧ m (-3) = (j : ℚ) ∧
  m (-4) = ((n + 4 : ℕ) : ℚ) ∧
  (∀ a : ℤ, 0 ≤ a → a < n + 42 → m a = input.getD a.toNat 0) ∧
  (∀ a : ℤ, (n : ℤ) + 42 ≤ a → m a = if (a - (n + 42)) % 16 = 0 ∧ (a - (n + 42)) / 16 < j then
      input.getD ((a - (n + 42)) / 16).toNat 0 else 0) ∧
  (∀ a : ℤ, a < -6 → m a = 0)

set_option maxHeartbeats 1000000 in
theorem GlB_pro_iter {P : Program} {O : Oracle} (hP : Emb P 0 prologue) (input : List ℚ) (n : ℕ)
    (hlen : input.length = n + 4) {X B : ℕ} (hB : Nat.size X + 1 ≤ B)
    (hX : 16 * (n + 4) + n + 42 ≤ X) (hLB : listBits input ≤ B) (j : ℕ) (hj : j < n + 4)
    (s : State) (w : ℕ) (hA : GlB_At s 6 s.mem w) (hinv : GlB_Inv input n j s.mem) :
    GlB_Reach P O s (fun s' => s'.pc = 6 ∧ s'.halted = false ∧ GlB_Inv input n (j + 1) s'.mem ∧
      s'.work ≤ w + 9 * (3 * B + 20)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hinv
  have p6 : P.getD 6 Instr.halt = Instr.jlt (-3) (-4) 8 := GlB_pro_at hP 6 (by norm_num)
  have p8 : P.getD 8 Instr.halt = Instr.load (-5) (-3) := GlB_pro_at hP 8 (by norm_num)
  have p9 : P.getD (8 + 1) Instr.halt = Instr.const (-6) 16 := GlB_pro_at hP 9 (by norm_num)
  have p10 : P.getD (8 + 1 + 1) Instr.halt = Instr.mul (-6) (-6) (-3) :=
    GlB_pro_at hP 10 (by norm_num)
  have p11 : P.getD (8 + 1 + 1 + 1) Instr.halt = Instr.add (-6) (-6) (-1) :=
    GlB_pro_at hP 11 (by norm_num)
  have p12 : P.getD (8 + 1 + 1 + 1 + 1) Instr.halt = Instr.store (-6) (-5) :=
    GlB_pro_at hP 12 (by norm_num)
  have p13 : P.getD (8 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.const (-6) 1 :=
    GlB_pro_at hP 13 (by norm_num)
  have p14 : P.getD (8 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.add (-3) (-3) (-6) :=
    GlB_pro_at hP 14 (by norm_num)
  have p15 : P.getD (8 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.jlt (-3) (-1) 6 :=
    GlB_pro_at hP 15 (by norm_num)
  have hne : 1 ≤ input.length := by omega
  refine GlB_A_jlt (a := j) (b := n + 4) hA p6 i3 i4
    (GlB_cJ hB (by decide) (by decide) (by omega) (by omega) (by norm_num)) (fun s1 hs1 => ?_)
  rw [if_pos (by omega)] at hs1
  have hv : s.mem ((j : ℕ) : ℤ) = input.getD j 0 := by
    rw [i5 _ (by omega) (by omega)]; simp
  refine GlB_A_load (a := j) hs1 p8 i3 hv
    (GlB_cLS hB (by decide) (by decide) (by omega) (le_trans (GlB_bQ_input input j hne) hLB))
    (fun s2 hs2 => ?_)
  refine GlB_A_const hs2 p9 (GlB_cC hB (by decide) (a := 16) (by norm_num) (by omega))
    (fun s3 hs3 => ?_)
  refine GlB_A_mul (a := 16) (b := j) hs3 p10
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i3)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s4 hs4 => ?_)
  refine GlB_A_add (a := 16 * j) (b := n + 42) hs4 p11
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i1)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s5 hs5 => ?_)
  refine GlB_A_store (a := 16 * j + (n + 42)) (v := input.getD j 0) hs5 p12
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (GlB_cLS hB (by decide) (by decide) (by omega) (le_trans (GlB_bQ_input input j hne) hLB))
    (fun s6 hs6 => ?_)
  refine GlB_A_const hs6 p13 (GlB_cC hB (by decide) (a := 1) (by norm_num) (by omega))
    (fun s7 hs7 => ?_)
  refine GlB_A_add (a := j) (b := 1) hs7 p14
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i3)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s8 hs8 => ?_)
  refine GlB_A_jlt (a := j + 1) (b := n + 42) hs8 p15
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i1)
    (GlB_cJ hB (by decide) (by decide) (by omega) (by omega) (by norm_num)) (fun s9 hs9 => ?_)
  rw [if_pos (by omega)] at hs9
  apply GlB_R_done
  obtain ⟨hpc9, hh9, hm9, hw9⟩ := hs9
  refine ⟨hpc9, hh9, ?_, by omega⟩
  rw [hm9]
  refine ⟨?_, ?_, ?_, ?_, fun a ha1 ha2 => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i1
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i2
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i4
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i5 a ha1 ha2
  · by_cases ha' : a = ((16 * j + (n + 42) : ℕ) : ℤ)
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
      rw [if_pos (by omega)]
      have : ((a - (n + 42)) / 16).toNat = j := by omega
      rw [this]
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
      rw [i6 a ha]
      split_ifs <;> first | rfl | omega
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i7 a ha

theorem GlB_pro_loop {P : Program} {O : Oracle} (hP : Emb P 0 prologue) (input : List ℚ) (n : ℕ)
    (hlen : input.length = n + 4) {X B : ℕ} (hB : Nat.size X + 1 ≤ B)
    (hX : 16 * (n + 4) + n + 42 ≤ X) (hLB : listBits input ≤ B) (Q : State → Prop)
    (hexit : ∀ s, GlB_At s 6 s.mem ((6 + 10 * (n + 4)) * (3 * B + 20)) →
      GlB_Inv input n (n + 4) s.mem → GlB_Reach P O s Q) :
    ∀ e j s, j + e = n + 4 → GlB_At s 6 s.mem ((6 + 10 * j) * (3 * B + 20)) →
      GlB_Inv input n j s.mem → GlB_Reach P O s Q := by
  intro e
  induction e with
  | zero => intro j s hj hA hI; obtain rfl : j = n + 4 := by omega
            exact hexit s hA hI
  | succ e ih =>
    intro j s hj hA hI
    refine GlB_R_mono (GlB_pro_iter hP input n hlen hB hX hLB j (by omega) s _ hA hI) ?_
    rintro s' ⟨h1, h2, h3, h4⟩
    refine ih (j + 1) s' (by omega) ⟨h1, h2, rfl, ?_⟩ h3
    have e : (6 + 10 * (j + 1)) * (3 * B + 20) = (6 + 10 * j) * (3 * B + 20) + 10 * (3 * B + 20) := by
      ring
    rw [e]; omega

set_option maxHeartbeats 1000000 in
theorem GlB_pro_exit {P : Program} {O : Oracle} (hP : Emb P 0 prologue) (PL : ℕ)
    (input : List ℚ) (n k : ℕ) (hlen : input.length = n + 4)
    (h0 : input.getD 0 0 = (n : ℚ)) (h1 : input.getD 1 0 = (k : ℚ)) {B : ℕ}
    (hB : Nat.size ((layOf n k PL).RB + (layOf n k PL).N + 64) + 1 ≤ B) (w : ℕ)
    (s : State) (hA : GlB_At s 6 s.mem w) (hI : GlB_Inv input n (n + 4) s.mem) :
    GlB_Reach P O s (fun s' => s'.pc = prologue.length ∧
      RelS (layOf n k PL) (initHS input n s'.work) s' ∧ s'.work ≤ w + 17 * (3 * B + 20)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  have hX : (layOf n k PL).RB + (layOf n k PL).N + 64 =
      n + 42 + 16 * (n + k + 8) + (n + k + 8) + (n + k + 8) + 64 := rfl
  rw [hX] at hB
  have p6 : P.getD 6 Instr.halt = Instr.jlt (-3) (-4) 8 := GlB_pro_at hP 6 (by norm_num)
  have p7 : P.getD (6 + 1) Instr.halt = Instr.jlt (-4) (-1) 16 := GlB_pro_at hP 7 (by norm_num)
  have p16 : P.getD 16 Instr.halt = Instr.const 35 0 := GlB_pro_at hP 16 (by norm_num)
  have p17 : P.getD (16 + 1) Instr.halt = Instr.add 32 (-1) 35 := GlB_pro_at hP 17 (by norm_num)
  have p18 : P.getD (16 + 1 + 1) Instr.halt = Instr.add 36 0 1 := GlB_pro_at hP 18 (by norm_num)
  have p19 : P.getD (16 + 1 + 1 + 1) Instr.halt = Instr.const 37 8 :=
    GlB_pro_at hP 19 (by norm_num)
  have p20 : P.getD (16 + 1 + 1 + 1 + 1) Instr.halt = Instr.add 36 36 37 :=
    GlB_pro_at hP 20 (by norm_num)
  have p21 : P.getD (16 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.const 37 16 :=
    GlB_pro_at hP 21 (by norm_num)
  have p22 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.mul 37 37 36 :=
    GlB_pro_at hP 22 (by norm_num)
  have p23 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.add 33 32 37 :=
    GlB_pro_at hP 23 (by norm_num)
  have p24 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.add 34 33 36 :=
    GlB_pro_at hP 24 (by norm_num)
  have p25 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.const (-1) 0 :=
    GlB_pro_at hP 25 (by norm_num)
  have p26 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt =
      Instr.const (-2) 0 := GlB_pro_at hP 26 (by norm_num)
  have p27 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt =
      Instr.const (-3) 0 := GlB_pro_at hP 27 (by norm_num)
  have p28 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt =
      Instr.const (-4) 0 := GlB_pro_at hP 28 (by norm_num)
  have p29 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt =
      Instr.const (-5) 0 := GlB_pro_at hP 29 (by norm_num)
  have p30 : P.getD (16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Instr.halt =
      Instr.const (-6) 0 := GlB_pro_at hP 30 (by norm_num)
  have m0 : s.mem ((0 : ℕ) : ℤ) = ((n : ℕ) : ℚ) := by
    rw [i5 _ (by omega) (by omega)]; simpa using h0
  have m1 : s.mem ((1 : ℕ) : ℤ) = ((k : ℕ) : ℚ) := by
    rw [i5 _ (by omega) (by omega)]; simpa using h1
  refine GlB_A_jlt (a := n + 4) (b := n + 4) hA p6 i3 i4
    (GlB_cJ hB (by decide) (by decide) (by omega) (by omega) (by norm_num)) (fun s1 hs1 => ?_)
  rw [if_neg (by omega)] at hs1
  refine GlB_A_jlt (a := n + 4) (b := n + 42) hs1 p7 i4 i1
    (GlB_cJ hB (by decide) (by decide) (by omega) (by omega) (by norm_num)) (fun s2 hs2 => ?_)
  rw [if_pos (by omega)] at hs2
  refine GlB_A_const hs2 p16 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s3 hs3 => ?_)
  refine GlB_A_add (a := n + 42) (b := 0) hs3 p17
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact i1)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s4 hs4 => ?_)
  refine GlB_A_add (a := n) (b := k) hs4 p18
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact m0)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact m1)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s5 hs5 => ?_)
  refine GlB_A_const hs5 p19 (GlB_cC hB (by decide) (a := 8) (by norm_num) (by omega))
    (fun s6 hs6 => ?_)
  refine GlB_A_add (a := n + k) (b := 8) hs6 p20
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s7 hs7 => ?_)
  refine GlB_A_const hs7 p21 (GlB_cC hB (by decide) (a := 16) (by norm_num) (by omega))
    (fun s8 hs8 => ?_)
  refine GlB_A_mul (a := 16) (b := n + k + 8) hs8 p22
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s9 hs9 => ?_)
  refine GlB_A_add (a := n + 42 + 0) (b := 16 * (n + k + 8)) hs9 p23
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s10 hs10 => ?_)
  refine GlB_A_add (a := n + 42 + 0 + 16 * (n + k + 8)) (b := n + k + 8) hs10 p24
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s11 hs11 => ?_)
  refine GlB_A_const hs11 p25 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s12 hs12 => ?_)
  refine GlB_A_const hs12 p26 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s13 hs13 => ?_)
  refine GlB_A_const hs13 p27 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s14 hs14 => ?_)
  refine GlB_A_const hs14 p28 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s15 hs15 => ?_)
  refine GlB_A_const hs15 p29 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s16 hs16 => ?_)
  refine GlB_A_const hs16 p30 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s17 hs17 => ?_)
  apply GlB_R_done
  obtain ⟨hpc, hh, hm, hw⟩ := hs17
  refine ⟨by rw [hpc]; rfl, ⟨hh, le_rfl, ?_⟩, by omega⟩
  rw [hm]
  simp only [layOf]
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun o ho i hi => ?_, fun t ht => ?_, fun t ht => ?_, ?_,
    fun t ht => ?_⟩
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    rw [i5 _ (by omega) (by omega)]; simp [initHS]
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    try (push_cast; ring)
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    try (push_cast; ring)
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    try (push_cast; ring)
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    rw [i6 _ (by push_cast; omega)]
    show _ = if o = 0 ∧ i < n + 4 then input.getD i 0 else 0
    by_cases hc : o = 0 ∧ i < n + 4
    · rw [if_pos (by push_cast; omega), if_pos hc]
      have : ((((n + 42 : ℕ) : ℤ) + 16 * (i : ℤ) + (o : ℤ) - (n + 42)) / 16).toNat = i := by
        push_cast; omega
      rw [this]
    · rw [if_neg (by push_cast; omega), if_neg hc]
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    rw [i6 _ (by push_cast; omega), if_neg (by push_cast; omega)]; rfl
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    rw [i6 _ (by push_cast; omega), if_neg (by push_cast; omega)]; rfl
  · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; rfl
  · by_cases ht4 : t ≤ 4
    · interval_cases t <;> simp (disch := omega) only [GlB_set_ne, GlB_set_same] <;> rfl
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
      rw [i7 _ (by omega)]; rfl

set_option maxHeartbeats 1000000 in
theorem prologue_spec {O : Oracle} {P : Program} (hP : Emb P 0 prologue) (PL : ℕ)
    (hPL : prologue.length ≤ PL) (input : List ℚ) (n k : ℕ) (hlen : input.length = n + 4)
    (h0 : input.getD 0 0 = (n : ℚ)) (h1 : input.getD 1 0 = (k : ℚ)) :
    ∃ t s, run P O t (initState input) = PMF.pure s ∧ s.pc = prologue.length ∧
      RelS (layOf n k PL) (initHS input n s.work) s ∧
      s.work ≤ 1000 * (n + 5) * ((layOf n k PL).AW + listBits input + Nat.size PL + 10) := by
  set B := (layOf n k PL).AW + 1 + listBits input with hBdef
  have hB : Nat.size ((layOf n k PL).RB + (layOf n k PL).N + 64) + 1 ≤ B := by
    simp only [hBdef, Lay.AW]; omega
  have hX : 16 * (n + 4) + n + 42 ≤ (layOf n k PL).RB + (layOf n k PL).N + 64 := by
    simp only [layOf]; omega
  have hLB : listBits input ≤ B := by omega
  set C := 3 * B + 20 with hC
  suffices H : GlB_Reach P O (initState input) (fun s' => s'.pc = prologue.length ∧
      RelS (layOf n k PL) (initHS input n s'.work) s' ∧
      s'.work ≤ (6 + 10 * (n + 4)) * C + 17 * C) by
    obtain ⟨t, s', h1, h2, h3, h4⟩ := H
    refine ⟨t, s', h1, h2, h3, le_trans h4 ?_⟩
    have e : (6 + 10 * (n + 4)) * C + 17 * C = (10 * n + 63) * C := by ring
    rw [e]
    have hC' : C ≤ 3 * ((layOf n k PL).AW + listBits input + Nat.size PL + 10) := by omega
    calc (10 * n + 63) * C ≤ (13 * (n + 5)) * (3 * ((layOf n k PL).AW + listBits input +
          Nat.size PL + 10)) := Nat.mul_le_mul (by omega) hC'
      _ ≤ 1000 * (n + 5) * ((layOf n k PL).AW + listBits input + Nat.size PL + 10) := by
          ring_nf; omega
  have p0 : P.getD 0 Instr.halt = Instr.const (-1) 38 := GlB_pro_at hP 0 (by norm_num)
  have p1 : P.getD (0 + 1) Instr.halt = Instr.add (-1) (-1) 0 := GlB_pro_at hP 1 (by norm_num)
  have p2 : P.getD (0 + 1 + 1) Instr.halt = Instr.const (-2) 4 := GlB_pro_at hP 2 (by norm_num)
  have p3 : P.getD (0 + 1 + 1 + 1) Instr.halt = Instr.add (-1) (-1) (-2) :=
    GlB_pro_at hP 3 (by norm_num)
  have p4 : P.getD (0 + 1 + 1 + 1 + 1) Instr.halt = Instr.const (-3) 0 :=
    GlB_pro_at hP 4 (by norm_num)
  have p5 : P.getD (0 + 1 + 1 + 1 + 1 + 1) Instr.halt = Instr.add (-4) 0 (-2) :=
    GlB_pro_at hP 5 (by norm_num)
  have mi0 : (initState input).mem ((0 : ℕ) : ℤ) = ((n : ℕ) : ℚ) := by simpa [initState] using h0
  have hA0 : GlB_At (initState input) 0 (initState input).mem 0 := ⟨rfl, rfl, rfl, le_rfl⟩
  refine GlB_A_const hA0 p0 (GlB_cC hB (by decide) (a := 38) (by norm_num) (by omega))
    (fun s1 hs1 => ?_)
  refine GlB_A_add (a := 38) (b := n) hs1 p1
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact mi0)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s2 hs2 => ?_)
  refine GlB_A_const hs2 p2 (GlB_cC hB (by decide) (a := 4) (by norm_num) (by omega))
    (fun s3 hs3 => ?_)
  refine GlB_A_add (a := 38 + n) (b := 4) hs3 p3
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same])
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s4 hs4 => ?_)
  refine GlB_A_const hs4 p4 (GlB_cC hB (by decide) (a := 0) (by norm_num) (by omega))
    (fun s5 hs5 => ?_)
  refine GlB_A_add (a := n) (b := 4) hs5 p5
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; exact mi0)
    (by simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num)
    (GlB_cA hB (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
    (fun s6 hs6 => ?_)
  obtain ⟨hpc6, hh6, hm6, hw6⟩ := hs6
  have hI : GlB_Inv input n 0 s6.mem := by
    rw [hm6]
    refine ⟨?_, ?_, ?_, ?_, fun a ha1 ha2 => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; push_cast; ring
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; norm_num
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]; simp [initState, ha1]
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
      rw [if_neg (by omega)]
      simp only [initState, if_pos (show (0 : ℤ) ≤ a by omega)]
      exact List.getD_eq_default _ _ (by omega)
    · simp (disch := omega) only [GlB_set_ne, GlB_set_same]
      simp [initState, show ¬ (0 : ℤ) ≤ a by omega]
  refine GlB_pro_loop hP input n hlen hB hX hLB _ (fun s hA hI => ?_) (n + 4) 0 s6 (by omega)
    ⟨hpc6, hh6, rfl, by omega⟩ hI
  refine GlB_R_mono (GlB_pro_exit (O := O) hP PL input n k hlen h0 h1 hB _ s hA hI) ?_
  intro s' hs'
  exact GlB_R_done hs'

end P47


namespace P47
open SantaClausNSW.MaxMin
theorem Ev_sim (L : Lay) (hL : L.ok) {O : Oracle} {P : Program} {f : ℕ} {S : St} {h h' : HS}
    {b : ℕ} {s : State} {μ : PMF (List ℚ)} {bd : ℕ}
    (he : exe L O f S h = some h') (hP : Emb P b (comp S b)) (hPL : b + clen S ≤ L.PL)
    (hs : RelS L h s) (hpc : s.pc = b)
    (hk : ∀ s', RelS L h' s' → s'.pc = b + clen S → Ev P O s' μ bd) : Ev P O s μ bd := by
  obtain ⟨t, s', h1, h2, h3⟩ := sim L hL O P f S h h' b s he hP hPL hs hpc
  exact Ev_det h1 (hk s' h2 h3)

end P47



namespace P47
open SantaClausNSW.MaxMin

def testW (L : Lay) (h : HS) (x y : ℕ) : HS :=
  { h with w := h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) }

theorem exe_seq (L : Lay) (O : Oracle) (f : ℕ) (s t : St) (h : HS) :
    exe L O (f + 1) (.seq s t) h = (exe L O f s h).bind (exe L O f t) := rfl

theorem exe_ite (L : Lay) (O : Oracle) (f : ℕ) (x y : ℕ) (s t : St) (h : HS) :
    exe L O (f + 1) (.ite x y s t) h = if x < 32 ∧ y < 32 then
      (if h.sc x < h.sc y then exe L O f s (testW L h x y) else exe L O f t (testW L h x y))
      else none := rfl

theorem exe_loop (L : Lay) (O : Oracle) (f : ℕ) (x y : ℕ) (s : St) (h : HS) :
    exe L O (f + 1) (.loop x y s) h = if x < 32 ∧ y < 32 then
      (if h.sc x < h.sc y then (exe L O f s (testW L h x y)).bind (exe L O f (.loop x y s))
       else some (testW L h x y)) else none := rfl

theorem exe_mono (L : Lay) (O : Oracle) :
    ∀ (f : ℕ) (S : St) (h h' : HS), exe L O f S h = some h' → exe L O (f + 1) S h = some h' := by
  intro f
  induction f with
  | zero => intro S h h' H; simp [exe] at H
  | succ f ih =>
    intro S h h' H
    cases S with
    | seq s t =>
      rw [exe_seq] at H ⊢
      cases h1 : exe L O f s h with
      | none => simp [h1] at H
      | some h1v =>
        rw [h1] at H; simp only [Option.bind_some] at H
        rw [ih _ _ _ h1]; simp only [Option.bind_some]; exact ih _ _ _ H
    | ite x y s t =>
      rw [exe_ite] at H ⊢
      split_ifs at H ⊢ <;> first | exact ih _ _ _ H | simp at H
    | loop x y s =>
      rw [exe_loop] at H ⊢
      split_ifs at H ⊢ with h1 h2
      · cases h3 : exe L O f s (testW L h x y) with
        | none => rw [h3] at H; simp at H
        | some h3v =>
          rw [h3] at H; simp only [Option.bind_some] at H
          rw [ih _ _ _ h3]; simp only [Option.bind_some]; exact ih _ _ _ H
      · exact H
    | _ => simpa [exe] using H

theorem exe_mono' (L : Lay) (O : Oracle) {f f' : ℕ} {S : St} {h h' : HS}
    (H : exe L O f S h = some h') (hf : f ≤ f') : exe L O f' S h = some h' := by
  induction hf with
  | refl => exact H
  | step _ ih => exact exe_mono L O _ _ _ _ ih

def Runs (L : Lay) (O : Oracle) (S : St) (h h' : HS) : Prop := ∃ f, exe L O f S h = some h'

theorem Runs.seq {L O s t h h1 h2} (H1 : Runs L O s h h1) (H2 : Runs L O t h1 h2) :
    Runs L O (.seq s t) h h2 := by
  obtain ⟨f1, e1⟩ := H1; obtain ⟨f2, e2⟩ := H2
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [exe_seq]
  rw [exe_mono' L O e1 (le_max_left _ _)]
  simpa using exe_mono' L O e2 (le_max_right _ _)

theorem Runs.skip {L O h} : Runs L O .skip h h := ⟨1, rfl⟩

theorem Runs.ite_t {L O x y s t h h'} (hx : x < 32) (hy : y < 32) (hc : h.sc x < h.sc y)
    (H : Runs L O s (testW L h x y) h') : Runs L O (.ite x y s t) h h' := by
  obtain ⟨f, e⟩ := H
  exact ⟨f + 1, by rw [exe_ite]; simp only [hx, hy, hc, and_self, if_true]; exact e⟩

theorem Runs.ite_f {L O x y s t h h'} (hx : x < 32) (hy : y < 32) (hc : ¬ h.sc x < h.sc y)
    (H : Runs L O t (testW L h x y) h') : Runs L O (.ite x y s t) h h' := by
  obtain ⟨f, e⟩ := H
  exact ⟨f + 1, by rw [exe_ite]; simp only [hx, hy, hc, and_self, if_true, if_false]; exact e⟩

theorem Runs.loop_exit {L O x y s h} (hx : x < 32) (hy : y < 32) (hc : ¬ h.sc x < h.sc y) :
    Runs L O (.loop x y s) h (testW L h x y) :=
  ⟨1, by rw [exe_loop]; simp only [hx, hy, hc, and_self, if_true, if_false]⟩

theorem Runs.loop_step {L O x y s h h1 h2} (hx : x < 32) (hy : y < 32) (hc : h.sc x < h.sc y)
    (H1 : Runs L O s (testW L h x y) h1) (H2 : Runs L O (.loop x y s) h1 h2) :
    Runs L O (.loop x y s) h h2 := by
  obtain ⟨f1, e1⟩ := H1; obtain ⟨f2, e2⟩ := H2
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [exe_loop]; simp only [hx, hy, hc, and_self, if_true]
  rw [exe_mono' L O e1 (le_max_left _ _)]
  simpa using exe_mono' L O e2 (le_max_right _ _)

theorem Runs.loop_inv {L O x y s} (hx : x < 32) (hy : y < 32) (I : HS → Prop) (V : HS → ℕ)
    (hstep : ∀ h, I h → h.sc x < h.sc y → ∃ h1, Runs L O s (testW L h x y) h1 ∧ I h1 ∧ V h1 < V h) :
    ∀ h, I h → ∃ hf, I hf ∧ ¬ hf.sc x < hf.sc y ∧ Runs L O (.loop x y s) h (testW L hf x y) := by
  intro h
  induction hV : V h using Nat.strong_induction_on generalizing h with
  | _ v ih =>
    intro hI
    by_cases hc : h.sc x < h.sc y
    · obtain ⟨h1, hr, hI1, hlt⟩ := hstep h hI hc
      obtain ⟨hf, hIf, hcf, hrf⟩ := ih (V h1) (hV ▸ hlt) h1 rfl hI1
      exact ⟨hf, hIf, hcf, Runs.loop_step hx hy hc hr hrf⟩
    · exact ⟨h, hI, hc, Runs.loop_exit hx hy hc⟩

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

abbrev rN : ℕ := 0
abbrev rK : ℕ := 1
abbrev rB : ℕ := 2
abbrev rE : ℕ := 3
abbrev rF : ℕ := 4
abbrev rT1 : ℕ := 5
abbrev rT2 : ℕ := 6
abbrev rONE : ℕ := 7
abbrev rZERO : ℕ := 8
abbrev rVD : ℕ := 9
abbrev rCD : ℕ := 10
abbrev rPI : ℕ := 11
abbrev rFL : ℕ := 12
abbrev rMD : ℕ := 13
abbrev rBETA : ℕ := 14
abbrev rKAP : ℕ := 15
abbrev rPR : ℕ := 16
abbrev rTT : ℕ := 17
abbrev rLO : ℕ := 18
abbrev rHI : ℕ := 19
abbrev rMU : ℕ := 20
abbrev rXLO : ℕ := 21
abbrev rYLO : ℕ := 22
abbrev rXHI : ℕ := 23
abbrev rYHI : ℕ := 24
abbrev rXD : ℕ := 25
abbrev rYD : ℕ := 26
abbrev rDN : ℕ := 27
abbrev rTH : ℕ := 28
abbrev rVAL : ℕ := 29
abbrev rME : ℕ := 30
abbrev rMT : ℕ := 31

abbrev aIN : ℕ := 0
abbrev aCN : ℕ := 1
abbrev aOWN : ℕ := 2
abbrev aOM : ℕ := 3
abbrev aSA : ℕ := 4
abbrev aDD : ℕ := 5
abbrev aDLO : ℕ := 6
abbrev aDHI : ℕ := 7
abbrev aX1 : ℕ := 8
abbrev aX2 : ℕ := 9
abbrev aRR : ℕ := 11
abbrev aLD : ℕ := 12
abbrev aTS : ℕ := 13
abbrev aSV : ℕ := 15

def seqs : List St → St
  | [] => .skip
  | [s] => s
  | s :: t => .seq s (seqs t)

def forUp (i bnd : ℕ) (body : St) : St :=
  .seq (.const i 0) (.loop i bnd (.seq body (.add i i rONE)))

def ifEq (x y : ℕ) (s t : St) : St := .ite x y t (.ite y x t s)

def copyArr (o1 o2 : ℕ) : St := forUp rE rN (.seq (.ld rT1 o1 rE) (.st o2 rE rT1))

def zeroArr (o : ℕ) : St := forUp rE rN (.st o rE rZERO)

def demq : St := seqs [
  .qst rZERO rZERO,
  .qst rONE rPR,
  forUp rE rN (seqs [.ld rT1 aSA rE, .const rT2 2, .add rT2 rT2 rE, .qst rT2 rT1]),
  .const rT2 2, .add rT2 rT2 rN, .query rT2,
  forUp rE rN (seqs [.add rT2 rE rONE, .rld rT1 rT2, .st aDD rE rT1])]

def evalV (o : ℕ) : St := seqs [
  .qst rZERO rONE,
  forUp rE rN (seqs [.ld rT1 o rE, .add rT2 rE rONE, .qst rT2 rT1]),
  .add rT2 rN rONE, .query rT2,
  .rld rVD rONE]

def evalC (o : ℕ) : St := seqs [
  .const rCD 0,
  forUp rE rN (seqs [
    .ld rT1 o rE,
    ifEq rT1 rONE (seqs [
      .ld rPI aOWN rE,
      .const rFL 1,
      forUp rF rE (seqs [.ld rT1 o rF,
        ifEq rT1 rONE (seqs [.ld rT2 aOWN rF, ifEq rT2 rPI (.const rFL 0) .skip]) .skip]),
      ifEq rFL rONE (seqs [
        .const rT1 2, .qst rZERO rT1, .qst rONE rPI,
        forUp rF rN (seqs [.ld rT1 o rF, .ld rT2 aOWN rF, ifEq rT2 rPI .skip (.const rT1 0),
          .const rT2 2, .add rT2 rT2 rF, .qst rT2 rT1]),
        .const rT2 2, .add rT2 rT2 rN, .query rT2,
        .rld rT1 rONE, .add rCD rCD rT1]) .skip]) .skip])]

def evalXY (o : ℕ) : St := seqs [evalV o, evalC o,
  .ite rMD rONE (seqs [.add rXD rCD rZERO, .add rYD rVD rZERO])
                (seqs [.add rXD rVD rZERO, .mul rT1 rKAP rCD, .sub rYD rVD rT1])]

def price : St := .ite rMD rONE (.add rPR rTT rZERO) (seqs [.sub rT1 rONE rTT, .div rPR rKAP rT1])

def probe : St := seqs [price, demq, evalXY aDD]

def solveBody : St := seqs [
  .sub rT1 rYLO rYHI, .sub rT2 rXLO rXHI, .div rMU rT1 rT2,
  .const rFL 0,
  .ite rMD rONE .skip (.ite rMU rONE .skip (.const rFL 1)),
  .ite rFL rONE
    (seqs [.add rTT rMU rZERO, probe,
       .mul rT1 rMU rXD, .sub rT1 rYD rT1, .mul rT2 rMU rXLO, .sub rT2 rYLO rT2,
       .ite rT2 rT1
         (seqs [.add rT1 rLO rHI, .const rT2 2, .div rTT rT1 rT2, probe,
            .ite rBETA rXD
              (seqs [.add rLO rTT rZERO, copyArr aDD aDLO, .add rXLO rXD rZERO, .add rYLO rYD rZERO])
              (seqs [.add rHI rTT rZERO, copyArr aDD aDHI, .add rXHI rXD rZERO, .add rYHI rYD rZERO])])
         (.const rDN 1)])
    (.const rDN 1)]

def solve : St := seqs [
  .const rLO 0, .add rTT rLO rZERO, probe,
  copyArr aDD aDLO, .add rXLO rXD rZERO, .add rYLO rYD rZERO,
  .ite rBETA rXLO
    (seqs [
      .const rHI 1,
      .ite rMD rONE
        (seqs [.add rTT rHI rZERO, probe,
               .loop rBETA rXD (seqs [.add rHI rHI rHI, .add rTT rHI rZERO, probe]),
               copyArr aDD aDHI, .add rXHI rXD rZERO, .add rYHI rYD rZERO])
        (seqs [zeroArr aDHI, .const rXHI 0, .const rYHI 0]),
      .const rDN 0,
      .loop rDN rONE solveBody,
      .sub rT1 rBETA rXHI, .sub rT2 rXLO rXHI, .div rTH rT1 rT2,
      .mul rT1 rTH rYLO, .sub rT2 rONE rTH, .mul rT2 rT2 rYHI, .add rVAL rT1 rT2])
    (seqs [.const rTH 1, .add rVAL rYLO rZERO, copyArr aDLO aDHI])]

def S1 : St := seqs [
  .const rONE 1, .const rZERO 0,
  .ld rN aIN rZERO,
  .ld rK aIN rONE,
  .const rT1 3, .add rT1 rT1 rN, .ld rB aIN rT1,
  forUp rE rN (seqs [.const rT1 3, .add rT1 rT1 rE, .ld rT2 aIN rT1, .st aOWN rE rT2]),
  forUp rE rN (seqs [.ld rT1 aOWN rE, .add rVD rE rZERO, .const rFL 0,
     forUp rF rE (seqs [.ld rT2 aOWN rF,
        ifEq rT2 rT1 (.ite rFL rONE (seqs [.add rVD rF rZERO, .const rFL 1]) .skip) .skip]),
     .st aLD rE rVD]),
  .const 29 0, .add 30 rN rZERO]

def S2 : St := seqs [
  forUp rE rN (seqs [.ld rT1 aLD rE, .ld rT2 aCN rT1, .st aOM rE rT2, .sub rT2 rONE rT2,
    .st aSA rE rT2]),
  .const rMD 0, .add rBETA rB rZERO, .const rKAP 0, solve,
  .const rMT 0, .st aSV rMT rVAL,
  .ite rZERO rVAL
    (seqs [
      .add rT1 rB rB, .div rKAP rVAL rT1,
      .const rT1 2, .div rBETA rVAL rT1,
      forUp rE rN (seqs [.ld rT1 aOM rE, .st aSA rE rT1]),
      .const rMD 1, solve,
      .const rMT 1, .st aSV rMT rVAL,
      .const rMT 2, .st aSV rMT rTH,
      copyArr aDLO aX1, copyArr aDHI aX2,
      .const rME 0,
      .loop rME rN (seqs [
        .ld rT1 aLD rME,
        ifEq rT1 rME (seqs [.ld rT2 aOM rME, ifEq rT2 rONE (seqs [
            .ld rMT aOWN rME,
            forUp rE rN (seqs [.ld rT1 aOM rE, .ld rT2 aOWN rE, ifEq rT2 rMT (.const rT1 0) .skip,
              .st aSA rE rT1]),
            solve,
            .st aRR rME rVAL]) .skip]) .skip,
        .add rME rME rONE]),
      .const rMT 2, .ld rT1 aSV rMT, .qst rZERO rT1, .sub rT2 rONE rT1, .qst rONE rT2,
      .const rDN 2])
    (seqs [.qst rZERO rONE, .const rDN 1])]

def paySt : St := seqs [
  .ld rPI aOWN rME,
  .const rT1 2, .qst rZERO rT1, .qst rONE rPI,
  forUp rF rN (seqs [.ld rT1 aTS rF, .ld rT2 aOWN rF, ifEq rT2 rPI .skip (.const rT1 0),
     .const rT2 2, .add rT2 rT2 rF, .qst rT2 rT1]),
  .const rT2 2, .add rT2 rT2 rN, .query rT2, .rld rCD rONE,
  .const rFL 0, .const rXD 0, .const rYD 0,
  forUp rF rN (seqs [.ld rT2 aOWN rF, ifEq rT2 rPI (seqs [
      .ld rT1 aTS rF, ifEq rT1 rONE (.const rFL 1) .skip,
      .ld rT1 aX1 rF, ifEq rT1 rONE (.const rXD 1) .skip,
      .ld rT1 aX2 rF, ifEq rT1 rONE (.const rYD 1) .skip]) .skip]),
  .mul rT1 rTH rXD, .sub rT2 rONE rTH, .mul rT2 rT2 rYD, .add rPR rT1 rT2,
  .ld rT1 aRR rME, .sub rT1 rYLO rT1, .div rMU rT1 rKAP,
  .add rVD rCD rZERO,
  ifEq rFL rONE (.ite rZERO rPR (seqs [.div rT1 rMU rPR, .add rVD rVD rT1]) .skip) .skip,
  .add rT1 rN rPI, .ost rT1 rVD]

def S3 : St := seqs [
  .const rT2 0, .ld rT1 aSV rT2,
  .ite rZERO rT1 (.ite 31 rONE (copyArr aX1 aTS) (copyArr aX2 aTS)) (zeroArr aTS),
  forUp rE rN (seqs [.ld rT1 aTS rE, .ost rE rT1]),
  .const rT2 0, .ld rT1 aSV rT2,
  .ite rZERO rT1 (seqs [
     .const rMT 1, .ld rYLO aSV rMT,
     .const rMT 2, .ld rTH aSV rMT,
     .const rME 0,
     .loop rME rN (seqs [
        .ld rT1 aLD rME,
        ifEq rT1 rME (seqs [.ld rT2 aOM rME, ifEq rT2 rONE paySt .skip]) .skip,
        .add rME rME rONE])]) .skip,
  .add rT1 rN rK, .olen rT1]

section Ref
variable {n k : ℕ}

def ansD (O : Oracle) (p : ℚ) (A : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun e : Fin n => (O (0 :: p :: encSet A)).getD e 0 = 1)

def valQ (O : Oracle) (S : Finset (Fin n)) : ℚ := (O (1 :: encSet S)).getD 0 0

def costQ (O : Oracle) (i : ℕ) (S : Finset (Fin n)) : ℚ := (O (2 :: (i : ℚ) :: encSet S)).getD 0 0

def costTot (O : Oracle) (owner : Fin n → Fin k) (S : Finset (Fin n)) : ℚ :=
  ∑ i ∈ S.image owner, costQ O (i : ℕ) (S ∩ G owner i)

def priceF (cd : Bool) (κ t : ℚ) : ℚ := if cd then κ / (1 - t) else t

def Xf (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (κ : ℚ) (S : Finset (Fin n)) : ℚ :=
  if cd then valQ O S else costTot O owner S

def Yf (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (κ : ℚ) (S : Finset (Fin n)) : ℚ :=
  if cd then valQ O S - κ * costTot O owner S else valQ O S

def ansF (O : Oracle) (cd : Bool) (κ : ℚ) (A : Finset (Fin n)) (t : ℚ) : Finset (Fin n) :=
  ansD O (priceF cd κ t) A

structure SSt (n : ℕ) where
  lo : ℚ
  hi : ℚ
  Dlo : Finset (Fin n)
  Dhi : Finset (Fin n)

def slope (X Y : Finset (Fin n) → ℚ) (s : SSt n) : ℚ :=
  (Y s.Dlo - Y s.Dhi) / (X s.Dlo - X s.Dhi)

def round (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ) (cd : Bool)
    (s : SSt n) : Option (SSt n) :=
  if cd = true ∧ ¬ slope X Y s < 1 then none
  else if Y s.Dlo - slope X Y s * X s.Dlo < Y (ans (slope X Y s)) - slope X Y s * X (ans (slope X Y s)) then
    (if β < X (ans ((s.lo + s.hi) / 2)) then some ⟨(s.lo + s.hi) / 2, s.hi, ans ((s.lo + s.hi) / 2), s.Dhi⟩
     else some ⟨s.lo, (s.lo + s.hi) / 2, s.Dlo, ans ((s.lo + s.hi) / 2)⟩)
  else none

def iter (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ) (cd : Bool) :
    ℕ → SSt n → SSt n
  | 0, s => s
  | f + 1, s => match round ans X Y β cd s with
    | none => s
    | some s' => iter ans X Y β cd f s'

def dbl (ans : ℚ → Finset (Fin n)) (X : Finset (Fin n) → ℚ) (β : ℚ) : ℕ → ℚ → ℚ
  | 0, h => h
  | f + 1, h => if β < X (ans h) then dbl ans X β f (2 * h) else h

structure SRes (n : ℕ) where
  th : ℚ
  D1 : Finset (Fin n)
  D2 : Finset (Fin n)
  val : ℚ

def st0 (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (A : Finset (Fin n)) (β κ : ℚ) (f : ℕ) :
    SSt n :=
  ⟨0, (if cd then 1 else dbl (ansF O cd κ A) (Xf O owner cd κ) β f 1), ansF O cd κ A 0,
   (if cd then ∅ else ansF O cd κ A (dbl (ansF O cd κ A) (Xf O owner cd κ) β f 1))⟩

def solveF (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (A : Finset (Fin n)) (β κ : ℚ)
    (f : ℕ) : SRes n :=
  if β < Xf O owner cd κ (ansF O cd κ A 0) then
    let s := iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd f (st0 O owner cd A β κ f)
    let th := (β - Xf O owner cd κ s.Dhi) / (Xf O owner cd κ s.Dlo - Xf O owner cd κ s.Dhi)
    ⟨th, s.Dlo, s.Dhi, th * Yf O owner cd κ s.Dlo + (1 - th) * Yf O owner cd κ s.Dhi⟩
  else ⟨1, ansF O cd κ A 0, ansF O cd κ A 0, Yf O owner cd κ (ansF O cd κ A 0)⟩

open Classical in

noncomputable def solveL (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (A : Finset (Fin n))
    (β κ : ℚ) : SRes n :=
  if h : ∃ F, ∀ f ≥ F, solveF O owner cd A β κ f = solveF O owner cd A β κ F then
    solveF O owner cd A β κ (Classical.choose h)
  else ⟨0, ∅, ∅, 0⟩

noncomputable def mixSol (r : SRes n) : Finset (Fin n) → ℝ :=
  fun T => (r.th : ℝ) * (if T = r.D1 then 1 else 0) + (1 - (r.th : ℝ)) * (if T = r.D2 then 1 else 0)

end Ref

def SetArr {n : ℕ} (h : HS) (o : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ e : Fin n, h.ar o e = if e ∈ S then 1 else 0

def OwnArr {n k : ℕ} (h : HS) (owner : Fin n → Fin k) : Prop :=
  ∀ e : Fin n, h.ar aOWN e = ((owner e : ℕ) : ℚ)

def Frame (h h' : HS) (rs as : List ℕ) : Prop :=
  (∀ j, j ∉ rs → h'.sc j = h.sc j) ∧ (∀ o, o ∉ as → h'.ar o = h.ar o) ∧
  h'.out = h.out ∧ h'.olen = h.olen

structure Ctx (L : Lay) (n : ℕ) (h : HS) : Prop where
  hn : h.sc rN = (n : ℚ)
  h1 : h.sc rONE = 1
  h0 : h.sc rZERO = 0
  hN : n + 8 ≤ L.N

structure OK {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (σ : ℕ) : Prop where
  dem : ∀ (p : ℚ) (A : Finset (Fin n)), 0 ≤ p → ∃ D, D ⊆ A ∧ O (0 :: p :: encSet A) = encSet D
  val : ∀ S : Finset (Fin n), ∃ r : ℚ, O (1 :: encSet S) = [r] ∧ bitSizeQ r ≤ σ
  cost : ∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
    O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ bitSizeQ r ≤ σ

end P47


def MBFM47_C1_marker : ℕ := 0


