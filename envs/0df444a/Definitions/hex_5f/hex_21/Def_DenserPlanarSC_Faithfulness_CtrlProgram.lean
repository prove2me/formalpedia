-- Prove2me | Definitions.hex_5f.hex_21.Def_DenserPlanarSC_Faithfulness_CtrlProgram
-- name    : DenserPlanarSC_Faithfulness_CtrlProgram
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:13:30.129704+00:00
-- url     : https://prove2.me/theorems/5f21a580-2d30-50b9-bd11-857644a3bf7d
-- title:
--   The skew-tree controller as a word-RAM program with data-word XOR, every executed instruction charged one unit
-- statement:
--   The paper's classical controller (Theorem 3, clause 2: "updates not-yet-loaded data entries in $O(|\mathrm{sub}(p)|)$ work") made explicit as a machine in which instruction selection, addressing and execution are all charged.
--
--   **State.** A program counter $pc$, address registers $r:\mathbb N\to\mathbb N$, an address memory $M:\mathbb N\to\mathbb N$, and the working copy $s':\mathbb N\to\mathbb F_2^w$ of the skew data; the original skew data $s$ is read-only. For $n$ selection bits the address word has $\ell=n+2$ bits: every arithmetic result is reduced modulo $2^\ell$.
--
--   **Instructions** (register indices, jump targets and literals are part of the program text): `const d k` ($r[d]:=k\bmod2^\ell$); `add`, `sub`, `and`, `or`, `xor d a b` ($r[d]:=r[a]\circ r[b]\bmod 2^\ell$, subtraction modular, so $p\,\&\,(-p)$ is expressible); `load d a` ($r[d]:=M[r[a]]\bmod2^\ell$); `store a b` ($M[r[a]]:=r[b]$); `jmp t`; `jlt a b t` (jump if $r[a]<r[b]$); `jeq a b t` (jump if $r[a]=r[b]$); `xorData a b o` ($s'[r[a]]\mathrel{\oplus}=s[r[b]]$ if $o$, else $s'[r[b]]$; one whole data word; the target $r[a]$ is logged as a write); `halt` (moves $pc$ past the program). There is no multiplication and no instruction moves a data word into an address register, so data never steer control.
--
--   **Cost and stopping.** Every executed instruction, `halt` included, costs one unit. The machine stops when $pc$ lies outside the program. Running a program for at most $f$ steps from a state returns the number of executed instructions, the list of data-word write targets in execution order, the final state, and whether it stopped within the $f$ steps.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Theorem 3 clause 2, p. 40; proof of Theorem 3 (Construction, Classical work), p. 76

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM

set_option autoImplicit false

noncomputable section

/-!
# The classical controller of the skew-tree QROM: a word-RAM program with data-word XOR

arXiv:2605.30455v1, Theorem 3 clause 2 (p. 40: "the classical controller updates not-yet-loaded
data entries in O(|sub(p)|) work") and its proof (Appendix C 1, pp. 75-76). The paper names no
machine model; this file makes one explicit, so that *every* executed instruction — instruction
selection (control flow), addressing (address arithmetic, comparisons, memory moves) and execution
(data-word XORs) — is charged one unit.

**Machine.** A state has a program counter `pc`, address registers `reg : ℕ → ℕ`, an address memory
`mem : ℕ → ℕ` and the working copy `dat : ℕ → Word w` of the skew data; the original skew data `s`
is a read-only parameter. For `n` selection bits the address word has `ℓ = n + 2` bits: every
arithmetic result is reduced modulo `2^ℓ` (`wordMod n`), so registers never exceed `2^(n+2)`.
There is no multiplication, and no instruction moves a data word into an address register: data
never steers control.

**Instructions** (register indices `d a b`, jump targets `t` and literals `k` are part of the
program text):
* `const d k`: `reg[d] := k mod 2^ℓ`;
* `add`/`sub`/`and`/`or`/`xor d a b`: `reg[d] := reg[a] ∘ reg[b] mod 2^ℓ` (`sub` is modular, so
  `p & (−p)` is expressible);
* `load d a`: `reg[d] := mem[reg[a]] mod 2^ℓ`; `store a b`: `mem[reg[a]] := reg[b]`;
* `jmp t`; `jlt a b t` (jump if `reg[a] < reg[b]`); `jeq a b t` (jump if `reg[a] = reg[b]`);
* `xorData a b o`: `dat[reg[a]] := dat[reg[a]] ⊕ (if o then s else dat)[reg[b]]` — one whole data
  word, the unit of the published `DenserPlanarSC.theorem_3`; its target `reg[a]` is logged;
* `halt`: moves `pc` past the end of the program.

Every executed instruction, `halt` included, costs one unit. The machine stops when `pc` is outside
the program (`ctrlStep` returns `none`); `halt` is one way to get there.

`runEvent n P s f st` runs `P` from `st` for at most `f` steps and returns the number of executed
instructions, the list of data-word write targets (in execution order), the final state, and
whether the machine stopped (within the `f` steps). Once it has stopped, more fuel changes nothing.
-/

namespace DenserPlanarSC.Faithfulness

open DenserPlanarSC

/-- The instructions of the controller (see the module docstring). -/
inductive CtrlInstr where
  | const (d k : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | and (d a b : ℕ)
  | or (d a b : ℕ)
  | xor (d a b : ℕ)
  | load (d a : ℕ)
  | store (a b : ℕ)
  | jmp (t : ℕ)
  | jlt (a b t : ℕ)
  | jeq (a b t : ℕ)
  | xorData (a b : ℕ) (orig : Bool)
  | halt
  deriving DecidableEq

/-- A controller program: a finite list of instructions, addressed by `pc = 0, 1, …`. -/
abbrev CtrlProg := List CtrlInstr

/-- The controller state for `w`-bit data words: program counter, address registers, address
memory, and the working copy `dat` (the paper's `s′`) of the skew data. -/
structure CtrlState (w : ℕ) where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ
  dat : ℕ → Word w

/-- The address-word modulus `2^ℓ`, `ℓ = n + 2`, for `n` selection bits. -/
def wordMod (n : ℕ) : ℕ := 2 ^ (n + 2)

/-- One step of the controller with original skew data `s` (read-only): `none` if `pc` is outside
the program (the machine has stopped), otherwise the state after executing `P[pc]`. -/
def ctrlStep {w : ℕ} (n : ℕ) (P : CtrlProg) (s : ℕ → Word w) (st : CtrlState w) :
    Option (CtrlState w) :=
  let M := wordMod n
  let r := st.reg
  let setR (d v : ℕ) : CtrlState w :=
    { st with pc := st.pc + 1, reg := Function.update r d (v % M) }
  match P[st.pc]? with
  | none => none
  | some ins =>
    match ins with
    | .const d k => some (setR d k)
    | .add d a b => some (setR d (r a + r b))
    | .sub d a b => some (setR d (r a + (M - r b % M)))
    | .and d a b => some (setR d (r a &&& r b))
    | .or d a b => some (setR d (r a ||| r b))
    | .xor d a b => some (setR d (r a ^^^ r b))
    | .load d a => some (setR d (st.mem (r a)))
    | .store a b => some { st with pc := st.pc + 1, mem := Function.update st.mem (r a) (r b) }
    | .jmp t => some { st with pc := t }
    | .jlt a b t => some { st with pc := if r a < r b then t else st.pc + 1 }
    | .jeq a b t => some { st with pc := if r a = r b then t else st.pc + 1 }
    | .xorData a b o =>
        some { st with pc := st.pc + 1,
                       dat := Function.update st.dat (r a)
                         (st.dat (r a) + if o then s (r b) else st.dat (r b)) }
    | .halt => some { st with pc := P.length }

/-- The data-word write target of the instruction about to be executed in `st` (a one-element list
for `xorData`, empty otherwise). -/
def writeTarget {w : ℕ} (P : CtrlProg) (st : CtrlState w) : List ℕ :=
  match P[st.pc]? with
  | some (.xorData a _ _) => [st.reg a]
  | _ => []

/-- Run `P` from `st` for at most `f` steps. Returns `(work, writes, final state, stopped)`:
the number of executed instructions (each one unit), the data-word write targets in execution
order, the state reached, and whether the machine stopped (`pc` outside the program) within the
`f` steps. -/
def runEvent {w : ℕ} (n : ℕ) (P : CtrlProg) (s : ℕ → Word w) :
    ℕ → CtrlState w → ℕ × List ℕ × CtrlState w × Bool
  | 0, st => (0, [], st, (ctrlStep n P s st).isNone)
  | f + 1, st =>
    match ctrlStep n P s st with
    | none => (0, [], st, true)
    | some st' =>
      let r := runEvent n P s f st'
      (r.1 + 1, writeTarget P st ++ r.2.1, r.2.2.1, r.2.2.2)

end DenserPlanarSC.Faithfulness


