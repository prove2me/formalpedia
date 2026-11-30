-- Prove2me | Definitions.hex_3b.hex_28.Def_DetPermanentApprox_RAM_Core
-- name    : DetPermanentApprox_RAM_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:39:10.505684+00:00
-- url     : https://prove2.me/theorems/3b28c748-c427-48eb-97dc-4e662da4dadb
-- title:
--   Structured programs for the real pointer machine, with exact step counts
-- statement:
--   A structured imperative language on top of the real pointer machine $\mathcal M$ of `SmaleNinth_RealRAM`, together with a compiler into machine programs and a big-step semantics that counts machine steps exactly.
--
--   A *state* $\sigma=(\mathrm{regs},\mathrm{ptrs},\mathrm{mem})$ consists of real registers $\mathrm{regs}:\mathbb N\to\mathbb R$, integer pointers $\mathrm{ptrs}:\mathbb N\to\mathbb Z$ and real memory $\mathrm{mem}:\mathbb Z\to\mathbb R$. Statements are built from straight-line machine instructions, sequencing, two conditionals ($\mathrm{regs}\,r\le 0$ and $\mathrm{ptrs}\,q\le\mathrm{ptrs}\,q'$) and two while-loops (while $0<\mathrm{regs}\,r$; while $\mathrm{ptrs}\,q>\mathrm{ptrs}\,q'$). Each statement $s$ has a code length $|s|$ and compiles at offset $o$ into $|s|$ machine instructions with absolute jumps; the main program of $s$ is its code at offset $0$ followed by `accept`.
--
--   The relation $\mathrm{Exec}_G(s,\sigma,\sigma',t)$ states that running $s$ from $\sigma$ terminates in $\sigma'$ after exactly $t$ machine steps of the compiled code, that the predicate $G$ holds at every state visited, and that every division has a nonzero divisor. Costs: one step per instruction, one extra test step per branch (two on the else-branch, including the jump), and two control steps per loop iteration plus one for the final test.
--
--   Also provided: the componentwise invariant $\mathrm{RegBound}$, the trace invariant $\mathrm{TraceOK}_B$ (every register and memory cell is a rational of bit length $\le B$, every pointer has bit size $\le B$), and macros for sequences, pointer for-loops, register copy, real-to-pointer conversion, range sums and range fills.
--
--   This is the programming layer used to exhibit explicit algorithms with time and bit-length guarantees in the sense of `DetPermanentApprox_Main_Computation`.
--
--   **Formalization Note** Correctness of the compiler (machine runs match $\mathrm{Exec}$, giving `validRun`, `output` and `traceBound`) is proved in separate theorems, not in this definition file.
-- source:
--   Infrastructure for the computational model of Dong–Jain, A deterministic $(1+\varepsilon)^n$ approximation for the permanent of a nonnegative matrix (STOC 2027 submission #704), Theorem 1.1; machine model: SmaleNinth_RealRAM

import Mathlib
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM
import Definitions.hex_a4.hex_7a.Def_DetPermanentApprox_Main_Computation

/-!
A structured language compiled to the real pointer machine `SmaleNinth.RAMProgram`,
with a big-step semantics that counts exactly the low-level steps of the compiled code.
-/

namespace DetPermanentApprox.RAM

open SmaleNinth

/-- Machine state without program counter. -/
@[ext] structure St where
  regs : ℕ → ℝ
  ptrs : ℕ → ℤ
  mem : ℤ → ℝ

/-- Configuration at program counter `pc` with state `σ`. -/
def St.cfg (σ : St) (pc : ℕ) : RAMConfig := ⟨pc, σ.regs, σ.ptrs, σ.mem⟩

/-- The state part of a configuration. -/
def cfgSt (c : RAMConfig) : St := ⟨c.regs, c.ptrs, c.mem⟩

/-- Straight-line (non-control) instructions. -/
def IsStraight : RAMInstr → Prop
  | .const _ _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .div _ _ _ | .load _ _ | .store _ _
  | .pset _ _ | .pcopy _ _ | .pinc _ | .pdec _ => True
  | _ => False

/-- Effect of a straight-line instruction on the state. -/
noncomputable def opEff : RAMInstr → St → St
  | .const dst c, s => ⟨Function.update s.regs dst c, s.ptrs, s.mem⟩
  | .add dst i j, s => ⟨Function.update s.regs dst (s.regs i + s.regs j), s.ptrs, s.mem⟩
  | .sub dst i j, s => ⟨Function.update s.regs dst (s.regs i - s.regs j), s.ptrs, s.mem⟩
  | .mul dst i j, s => ⟨Function.update s.regs dst (s.regs i * s.regs j), s.ptrs, s.mem⟩
  | .div dst i j, s => ⟨Function.update s.regs dst (s.regs i / s.regs j), s.ptrs, s.mem⟩
  | .load dst q, s => ⟨Function.update s.regs dst (s.mem (s.ptrs q)), s.ptrs, s.mem⟩
  | .store q i, s => ⟨s.regs, s.ptrs, Function.update s.mem (s.ptrs q) (s.regs i)⟩
  | .pset q c, s => ⟨s.regs, Function.update s.ptrs q c, s.mem⟩
  | .pcopy q q', s => ⟨s.regs, Function.update s.ptrs q (s.ptrs q'), s.mem⟩
  | .pinc q, s => ⟨s.regs, Function.update s.ptrs q (s.ptrs q + 1), s.mem⟩
  | .pdec q, s => ⟨s.regs, Function.update s.ptrs q (s.ptrs q - 1), s.mem⟩
  | _, s => s

/-- The divisor of a division instruction is nonzero. -/
def DivOK : RAMInstr → St → Prop
  | .div _ _ j, s => s.regs j ≠ 0
  | _, _ => True

/-- Structured programs. -/
inductive Stmt : Type
  /-- Do nothing (no code). -/
  | skip
  /-- A straight-line instruction. -/
  | op (i : RAMInstr)
  /-- Sequential composition. -/
  | seq (a b : Stmt)
  /-- `if regs r ≤ 0 then a else b`. -/
  | ifle (r : ℕ) (a b : Stmt)
  /-- `if ptrs q ≤ ptrs q' then a else b`. -/
  | ifple (q q' : ℕ) (a b : Stmt)
  /-- `while 0 < regs r do body`. -/
  | whileGt (r : ℕ) (body : Stmt)
  /-- `while ptrs q' < ptrs q do body` (exit when `ptrs q ≤ ptrs q'`). -/
  | whilePgt (q q' : ℕ) (body : Stmt)

namespace Stmt

/-- Code length. -/
def len : Stmt → ℕ
  | skip => 0
  | op _ => 1
  | seq a b => a.len + b.len
  | ifle _ a b => a.len + b.len + 2
  | ifple _ _ a b => a.len + b.len + 2
  | whileGt _ body => body.len + 2
  | whilePgt _ _ body => body.len + 2

/-- Compilation to code placed at absolute position `off`. Unconditional jumps are
`pjle 0 0 target`. -/
def compile : Stmt → ℕ → List RAMInstr
  | skip, _ => []
  | op i, _ => [i]
  | seq a b, off => a.compile off ++ b.compile (off + a.len)
  | ifle r a b, off =>
      [RAMInstr.jle r (off + b.len + 2)] ++ b.compile (off + 1) ++
        [RAMInstr.pjle 0 0 (off + b.len + 2 + a.len)] ++ a.compile (off + b.len + 2)
  | ifple q q' a b, off =>
      [RAMInstr.pjle q q' (off + b.len + 2)] ++ b.compile (off + 1) ++
        [RAMInstr.pjle 0 0 (off + b.len + 2 + a.len)] ++ a.compile (off + b.len + 2)
  | whileGt r body, off =>
      [RAMInstr.jle r (off + body.len + 2)] ++ body.compile (off + 1) ++ [RAMInstr.pjle 0 0 off]
  | whilePgt q q' body, off =>
      [RAMInstr.pjle q q' (off + body.len + 2)] ++ body.compile (off + 1) ++ [RAMInstr.pjle 0 0 off]

end Stmt

open Stmt

/-- Big-step semantics. `Exec G s σ σ' t`: running `s` from `σ` ends in `σ'` after exactly
`t` steps of the compiled code; every visited state satisfies `G`; every division is legal. -/
inductive Exec (G : St → Prop) : Stmt → St → St → ℕ → Prop
  | skip {σ} : G σ → Exec G .skip σ σ 0
  | op {i σ} : IsStraight i → G σ → G (opEff i σ) → DivOK i σ → Exec G (.op i) σ (opEff i σ) 1
  | seq {a b σ σ₁ σ₂ t₁ t₂} : Exec G a σ σ₁ t₁ → Exec G b σ₁ σ₂ t₂ →
      Exec G (.seq a b) σ σ₂ (t₁ + t₂)
  | ifleT {r a b σ σ' t} : σ.regs r ≤ 0 → Exec G a σ σ' t → Exec G (.ifle r a b) σ σ' (t + 1)
  | ifleF {r a b σ σ' t} : ¬ σ.regs r ≤ 0 → Exec G b σ σ' t → Exec G (.ifle r a b) σ σ' (t + 2)
  | ifpleT {q q' a b σ σ' t} : σ.ptrs q ≤ σ.ptrs q' → Exec G a σ σ' t →
      Exec G (.ifple q q' a b) σ σ' (t + 1)
  | ifpleF {q q' a b σ σ' t} : ¬ σ.ptrs q ≤ σ.ptrs q' → Exec G b σ σ' t →
      Exec G (.ifple q q' a b) σ σ' (t + 2)
  | whileGtExit {r body σ} : G σ → σ.regs r ≤ 0 → Exec G (.whileGt r body) σ σ 1
  | whileGtStep {r body σ σ₁ σ₂ t₁ t₂} : ¬ σ.regs r ≤ 0 → Exec G body σ σ₁ t₁ →
      Exec G (.whileGt r body) σ₁ σ₂ t₂ → Exec G (.whileGt r body) σ σ₂ (t₁ + 2 + t₂)
  | whilePgtExit {q q' body σ} : G σ → σ.ptrs q ≤ σ.ptrs q' → Exec G (.whilePgt q q' body) σ σ 1
  | whilePgtStep {q q' body σ σ₁ σ₂ t₁ t₂} : ¬ σ.ptrs q ≤ σ.ptrs q' → Exec G body σ σ₁ t₁ →
      Exec G (.whilePgt q q' body) σ₁ σ₂ t₂ → Exec G (.whilePgt q q' body) σ σ₂ (t₁ + 2 + t₂)

/-- The whole program: compiled body followed by `accept`. -/
def mainProgram (s : Stmt) : RAMProgram := s.compile 0 ++ [RAMInstr.accept]

/-- The initial state of `DetPermanentApprox.Main.run` on input list `input`. -/
noncomputable def initSt (input : List ℝ) : St :=
  ⟨fun _ => 0, fun _ => 0, fun a => if 0 ≤ a then input.getD a.toNat 0 else 0⟩

/-- Componentwise bound: every register and memory cell satisfies `okR`, every pointer `okP`. -/
def RegBound (okR : ℝ → Prop) (okP : ℤ → Prop) (σ : St) : Prop :=
  (∀ r, okR (σ.regs r)) ∧ (∀ a, okR (σ.mem a)) ∧ (∀ p, okP (σ.ptrs p))

/-- Trace predicate: all registers and memory cells are rationals of length ≤ `B`, all pointers
have binary size ≤ `B`. -/
def TraceOK (B : ℕ) : St → Prop :=
  RegBound (fun v => ∃ q : ℚ, v = (q : ℝ) ∧ Main.rationalLength q ≤ B)
    (fun z => z.natAbs.size ≤ B)

namespace Stmt

/-- Sequential composition of a list of statements. -/
def seqs : List Stmt → Stmt
  | [] => skip
  | s :: l => seq s (seqs l)

/-- `while ptrs i < ptrs hi do (body; i := i + 1)`. -/
def forUp (i hi : ℕ) (body : Stmt) : Stmt := whilePgt hi i (seq body (op (.pinc i)))

/-- `d := regs s` (requires `d ≠ s`). -/
def copyReg (d s : ℕ) : Stmt := seq (op (.const d 0)) (op (.add d d s))

/-- If `regs r` is a natural number `N`, set pointer `q := N` by counting (cost `4N+5`);
scratch registers `tmp`, `one`. -/
def realToPtr (r q tmp one : ℕ) : Stmt :=
  seqs [op (.pset q 0), op (.const one 1), copyReg tmp r,
    whileGt tmp (seq (op (.sub tmp tmp one)) (op (.pinc q)))]

/-- `acc := Σ_{ptrs i ≤ a < ptrs hi} mem a`, advancing `i` to `ptrs hi`; scratch `tmp`. -/
def sumRange (acc tmp i hi : ℕ) : Stmt :=
  seq (op (.const acc 0)) (forUp i hi (seq (op (.load tmp i)) (op (.add acc acc tmp))))

/-- Store `regs z` into every cell `ptrs i ≤ a < ptrs hi`, advancing `i` to `ptrs hi`. -/
def fillRange (i hi z : ℕ) : Stmt := forUp i hi (op (.store i z))

end Stmt

end DetPermanentApprox.RAM


