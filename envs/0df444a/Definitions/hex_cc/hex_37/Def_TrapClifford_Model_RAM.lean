-- Prove2me | Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
-- name    : TrapClifford_Model_RAM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:24.92274+00:00
-- url     : https://prove2.me/theorems/cc37f68a-aad5-5a4c-8c4a-debeb28776fa
-- title:
--   Randomized word RAM: runs, output laws, running time, $\tilde O$ factor
-- statement:
--   The cost model for sampling and for classical algorithms is a **randomized word RAM** (footnote 2, p. 8). A program is a finite list of instructions over registers and memory cells indexed by natural numbers: load a constant, $+$, $-$, $\times$, integer division and comparison (all reduced modulo $2^w$), indirect load and store, `rand` (write a uniformly random $w$-bit word), a conditional jump and halt. The input words occupy memory cells $0,1,\dots$; at halting, register $0$ holds the output length $L$ and register $1$ its start address $p$, and the output is $\mathrm{mem}[p],\dots,\mathrm{mem}[p+L-1]$. A **machine** is a program with a word-size constant $\kappa$; at size parameter $n$ its words have
--   $$w(n)=\kappa\,(\lfloor\log_2 n\rfloor+1)=\Theta(\log n)\text{ bits}.$$
--
--   Every executed instruction costs one step, and step $i$ may consume the $i$-th random word. Hence
--   $$\Pr[P \text{ halts within } t \text{ steps with an output in } E]=\frac{\#\{\tau\in\{0,\dots,2^w-1\}^t : \text{the run on }\tau\text{ halts by } t,\ \text{output}\in E\}}{2^{wt}},$$
--   and the output law is the increasing limit over $t$. The same construction gives expectations $\mathbb E[g(\text{output})]$ of nonnegative functions. The module also fixes: "possible output" (some finite run produces it); "halts within $T$ steps on every random tape"; polynomial-time computable functions $\mathbb N\to\mathbb N$; the factor $\log_2(n+2)^K$ used to write $\tilde O(f)=O(f\cdot\mathrm{polylog}\,n)$; and negligibility along powers of two.
--
--   These are the resources the paper's efficiency claims bound: sampling time (Definition 2.2), the running time of Algorithms 1–3 (Lemmas 2.9, 2.15) and the running time $T(n)$ of the algorithms of Section 4.
--
--   **Formalization Note** Non-halting runs contribute nothing to output laws. Negligible functions are the published `PPADSIS.SubexpSIS.Negligible` (nonnegative, eventually below $n^{-c}$ for every $c>0$).
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 8, footnote 2; Section 1.3 (p. 5)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible

set_option autoImplicit false

open scoped ENNReal

namespace TrapClifford

/-!
# The randomized word RAM (cost model of sampling and of classical algorithms)

Hhan–Lee, *Trapdoored Clifford Operators and Applications*, arXiv:2610.01848v1, p. 8, footnote 2:
"We use a randomized word RAM with Θ(log n)-bit words". Sampling time (Definition 2.2), the running
time of Algorithms 1–3 (Lemmas 2.9, 2.15) and the running time `T(n)` of the classical algorithms of
Section 4 are step counts of programs of this machine.
-/

/-- One instruction of the word RAM. Registers and memory cells are indexed by natural numbers;
every arithmetic result is reduced modulo `2^w` (`w` the word size). `rand d` writes a uniformly
random word into register `d`; `jz r t` jumps to instruction `t` when register `r` holds `0`. -/
inductive Instr : Type
  | const (d v : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | lt (d a b : ℕ)
  | load (d a : ℕ)
  | store (a s : ℕ)
  | rand (d : ℕ)
  | jz (r t : ℕ)
  | halt

/-- A word-RAM program: a finite list of instructions, executed from instruction `0`. -/
abbrev Program : Type := List Instr

/-- A machine configuration: program counter, registers, memory, halting flag and the number of
steps executed so far. -/
structure RAMState where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ
  halted : Bool
  time : ℕ

/-- The initial configuration on input `x`: the input words occupy memory cells `0, 1, …`,
all registers and all other cells hold `0`. -/
def RAMState.init (x : List ℕ) : RAMState :=
  { pc := 0, reg := fun _ => 0, mem := fun i => x.getD i 0, halted := false, time := 0 }

/-- One step of program `P` with word size `w`, where `r` is the random word offered to this
step (used only by `rand`). A halted machine does not move. Leaving the program halts. Every
executed instruction costs one time unit. -/
def RAMState.step (P : Program) (w r : ℕ) (s : RAMState) : RAMState :=
  if s.halted then s else
  match P[s.pc]? with
  | none => { s with halted := true }
  | some ins =>
    let s' : RAMState := { s with time := s.time + 1, pc := s.pc + 1 }
    match ins with
    | .const d v => { s' with reg := Function.update s.reg d (v % 2 ^ w) }
    | .add d a b => { s' with reg := Function.update s.reg d ((s.reg a + s.reg b) % 2 ^ w) }
    | .sub d a b => { s' with reg := Function.update s.reg d ((s.reg a - s.reg b) % 2 ^ w) }
    | .mul d a b => { s' with reg := Function.update s.reg d ((s.reg a * s.reg b) % 2 ^ w) }
    | .div d a b => { s' with reg := Function.update s.reg d ((s.reg a / s.reg b) % 2 ^ w) }
    | .lt d a b => { s' with reg := Function.update s.reg d (if s.reg a < s.reg b then 1 else 0) }
    | .load d a => { s' with reg := Function.update s.reg d (s.mem (s.reg a) % 2 ^ w) }
    | .store a v => { s' with mem := Function.update s.mem (s.reg a) (s.reg v) }
    | .rand d => { s' with reg := Function.update s.reg d (r % 2 ^ w) }
    | .jz c t => if s.reg c = 0 then { s' with pc := t } else s'
    | .halt => { s' with halted := true }

/-- The configuration after `t` steps on input `x`, step `i` being offered the random word
`tape i`. -/
def run (P : Program) (w : ℕ) (tape : ℕ → ℕ) (x : List ℕ) : ℕ → RAMState
  | 0 => RAMState.init x
  | t + 1 => (run P w tape x t).step P w (tape t)

/-- The output of a configuration: register `0` holds its length `L`, register `1` its start
address `p`; the output is the word list `mem[p], …, mem[p+L-1]`. -/
def RAMState.output (s : RAMState) : List ℕ :=
  (List.range (s.reg 0)).map fun i => s.mem (s.reg 1 + i)

/-- A finite random tape of `t` words of `w` bits, extended by `0`. -/
def tapeOf {t w : ℕ} (τ : Fin t → Fin (2 ^ w)) : ℕ → ℕ :=
  fun i => if h : i < t then (τ ⟨i, h⟩ : ℕ) else 0

open Classical in
/-- `Pr[P halts within t steps on input x and its output satisfies E]`, the probability over the
`t` uniformly random words the run may consume (step `i` consumes at most word `i`). -/
noncomputable def probWithin (P : Program) (w : ℕ) (x : List ℕ) (t : ℕ) (E : List ℕ → Prop) :
    ℝ≥0∞ :=
  ((Finset.univ.filter fun τ : Fin t → Fin (2 ^ w) =>
      (run P w (tapeOf τ) x t).halted = true ∧ E (run P w (tapeOf τ) x t).output).card : ℝ≥0∞) /
    ((2 : ℝ≥0∞) ^ w) ^ t

/-- `Pr[P halts on input x with an output satisfying E]` (over all finite running times). -/
noncomputable def prob (P : Program) (w : ℕ) (x : List ℕ) (E : List ℕ → Prop) : ℝ≥0∞ :=
  ⨆ t : ℕ, probWithin P w x t E

/-- `E[g(output) ; P halts within t steps]` for a nonnegative function `g` of the output. -/
noncomputable def expectWithin (P : Program) (w : ℕ) (x : List ℕ) (t : ℕ)
    (g : List ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ τ : Fin t → Fin (2 ^ w),
      if (run P w (tapeOf τ) x t).halted = true then g (run P w (tapeOf τ) x t).output else 0) /
    ((2 : ℝ≥0∞) ^ w) ^ t

/-- `E[g(output) ; P halts]`: the expectation of `g` over the output law of `P` on input `x`
(non-halting runs contribute `0`). -/
noncomputable def expect (P : Program) (w : ℕ) (x : List ℕ) (g : List ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℕ, expectWithin P w x t g

/-- `o` is a possible output of `P` on input `x`: some finite run halts with output `o`. -/
def CanOutput (P : Program) (w : ℕ) (x : List ℕ) (o : List ℕ) : Prop :=
  ∃ (t : ℕ) (τ : Fin t → Fin (2 ^ w)),
    (run P w (tapeOf τ) x t).halted = true ∧ (run P w (tapeOf τ) x t).output = o

/-- The word size `Θ(log n)` of a machine family with word-size constant `κ`:
`w(n) = κ · (⌊log₂ n⌋ + 1)` bits (footnote 2, p. 8). -/
def wordSize (κ n : ℕ) : ℕ := κ * (Nat.log 2 n + 1)

/-- A machine: a program together with its word-size constant. -/
structure Machine where
  prog : Program
  κ : ℕ

/-- `M` halts within `T` steps on input `x` (at word size `w(n)`) for every random tape. -/
def Machine.HaltsWithin (M : Machine) (n : ℕ) (x : List ℕ) (T : ℕ) : Prop :=
  probWithin M.prog (wordSize M.κ n) x T (fun _ => True) = 1

/-- `Pr[M on input x halts within T steps with an output satisfying E]` at word size `w(n)`. -/
noncomputable def Machine.probWithin (M : Machine) (n : ℕ) (x : List ℕ) (T : ℕ)
    (E : List ℕ → Prop) : ℝ≥0∞ :=
  TrapClifford.probWithin M.prog (wordSize M.κ n) x T E

/-- A function `f : ℕ → ℕ` is computable in polynomial time: one machine maps input `[n]` to the
output `[f n]` within `(n+2)^k` steps on every random tape. -/
def PolyTimeNat (f : ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (k : ℕ), ∀ n : ℕ,
    M.probWithin n [n] ((n + 2) ^ k) (fun o => o = [f n]) = 1

/-- The polylogarithmic factor `log₂(n+2)^K` used to write `Õ(f) = O(f · polylog n)`
(Section 1.3, p. 5). The shift by `2` only changes finitely many values and keeps the factor
`≥ 1`. -/
noncomputable def polylog (K : ℕ) (n : ℕ) : ℝ := Real.logb 2 ((n : ℝ) + 2) ^ K

/-- A real function is polynomially bounded: `T n ≤ (n+2)^k` for all `n`. -/
def PolyBoundedR (T : ℕ → ℝ) : Prop := ∃ k : ℕ, ∀ n : ℕ, T n ≤ ((n : ℝ) + 2) ^ k

/-- `IsPow2 n`: `n` is a power of two. -/
def IsPow2 (n : ℕ) : Prop := ∃ j : ℕ, n = 2 ^ j

open Classical in
/-- A function is negligible along powers of two: its restriction to powers of two (and `0`
elsewhere) is negligible. Used for the lemmas of Section 2.3, which assume "the initial dimension
`n` is a sufficiently large power of 2" (p. 9). -/
def NegligibleOnPow2 (f : ℕ → ℝ) : Prop :=
  PPADSIS.SubexpSIS.Negligible (fun n => if IsPow2 n then f n else 0)

end TrapClifford


