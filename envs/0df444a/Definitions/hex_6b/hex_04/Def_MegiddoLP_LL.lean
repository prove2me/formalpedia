-- Prove2me | Definitions.hex_6b.hex_04.Def_MegiddoLP_LL
-- name    : MegiddoLP_LL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:38:05.71713+00:00
-- url     : https://prove2.me/theorems/6b04a62f-1525-5629-8e3c-179ef13ca016
-- title:
--   A list language compiled to the real pointer machine
-- statement:
--   A structured **list language** (LL) and its compiler to the platform's real pointer machine `SmaleNinth.RAMProgram`, used to implement Megiddo's fixed-dimension linear-programming algorithm with a step count that is linear in the number of constraints.
--
--   **Layer 1 (`Stmt`, `Exec`).** Structured statements over the machine state (real registers, integer pointer registers, memory $\mathbb Z\to\mathbb R$): straight-line instructions, sequencing, conditionals on the sign of a register or on a pointer comparison, and while loops. `Stmt.compile` lays the code out with absolute jumps; the big-step relation `Exec s σ σ' t` records that the compiled code takes exactly $t$ machine steps from $\sigma$ to $\sigma'$.
--
--   **Layer 2 (`OS`, `RS`, `LExec`).** Programs over *scalar variables* (real numbers) and *list variables* (finite lists of rows $\mathbb N\to\mathbb R$). Besides assignments, conditionals and loops on scalars, a program can clear a list, *scan* a list row by row (optionally advancing a cursor on a second list) with a row body that may update scalars and append rows to other lists, scan or drop the last $k$ rows of a list ($k$ held in a scalar), and load the rows $(A_i,b_i)$ of an input in the `encodeLP` layout. `LExec inp P E E' c` is a big-step semantics with an abstract cost $c$: one unit per statement and one per row scanned, dropped or loaded.
--
--   **Representation and compiler.** List variable $L<V$ stores entry $j<W$ of its row $r$ at memory address $-K(r+1)+WL+j$ with $K=WV$, and pointer register $8+L$ holds $-K(\mathrm{len}+1)$. `cOS` compiles a program to `Stmt`; `mainProgram W V P` initialises all lists, runs the compiled program and accepts iff scalar $0$ is positive.
--
--   **Formalization Note.** The semantics never refers to the memory layout, so algorithms can be verified at the level of lists, and a single compiler-correctness theorem transfers the abstract cost to machine steps.
-- source:
--   Infrastructure for: N. Megiddo, Linear programming in linear time when the dimension is fixed, J. ACM 31(1):114-127, 1984 (https://doi.org/10.1145/2422.322418), Abstract and §5; machine: SmaleNinth.RAMProgram (Def_SmaleNinth_RealRAM).

import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM

/-!
A structured "list language" and its compiler to the real pointer machine
`SmaleNinth.RAMProgram`.

Layer 1 (`Stmt`): structured statements over registers / pointers / memory, compiled with
absolute jumps; `Exec` is a big-step semantics counting exactly the machine steps.

Layer 2 (`OS`, `RS`): programs over scalar variables (real registers) and list variables
(lists of rows `ℕ → ℝ`), with sequential scans of a list (optionally with a cursor on a second
list) whose body may emit rows to other lists. `LExec` is a big-step semantics with an
abstract cost (one unit per statement plus one per scanned / dropped / loaded row).
List variable `L` (`L < V`) is stored interleaved: entry `j < W` of row `r` lives at memory
address `-K(r+1) + W L + j` with `K = W V`, and pointer register `8 + L` holds `-K(len+1)`.
-/

namespace MegiddoLP.LL

open SmaleNinth

/-! ### Layer 1: structured statements -/

/-- Machine state without program counter. -/
@[ext] structure St where
  regs : ℕ → ℝ
  ptrs : ℕ → ℤ
  mem : ℤ → ℝ

/-- Configuration at program counter `pc` with state `σ`. -/
def St.cfg (σ : St) (pc : ℕ) : RAMConfig := ⟨pc, σ.regs, σ.ptrs, σ.mem⟩

/-- Straight-line (non-control) instructions. -/
def IsStraight : RAMInstr → Prop
  | .const _ _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .div _ _ _ | .load _ _ | .store _ _
  | .pset _ _ | .pcopy _ _ | .pinc _ | .pdec _ => True
  | _ => False

/-- Effect of a straight-line instruction. -/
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

/-- Structured statements. -/
inductive Stmt : Type
  | skip
  | op (i : RAMInstr)
  | seq (a b : Stmt)
  /-- `if regs r ≤ 0 then a else b`. -/
  | ifle (r : ℕ) (a b : Stmt)
  /-- `if ptrs q ≤ ptrs q' then a else b`. -/
  | ifple (q q' : ℕ) (a b : Stmt)
  /-- `while 0 < regs r do body`. -/
  | whileGt (r : ℕ) (body : Stmt)
  /-- `while ¬ ptrs q ≤ ptrs q' do body`. -/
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

/-- Compilation to code placed at absolute position `off`; unconditional jumps are `pjle 0 0`. -/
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
      [RAMInstr.pjle q q' (off + body.len + 2)] ++ body.compile (off + 1) ++
        [RAMInstr.pjle 0 0 off]

/-- Sequential composition of a list of statements. -/
def seqs : List Stmt → Stmt
  | [] => skip
  | s :: l => seq s (seqs l)

/-- `n` copies of a statement in sequence. -/
def rep (n : ℕ) (s : Stmt) : Stmt := seqs (List.replicate n s)

/-- `d := regs s`. -/
def copyReg (d s : ℕ) : Stmt := seq (op (.const d 0)) (op (.add d d s))

end Stmt

open Stmt

/-- Big-step semantics: running `s` from `σ` ends in `σ'` after exactly `t` machine steps. -/
inductive Exec : Stmt → St → St → ℕ → Prop
  | skip {σ} : Exec .skip σ σ 0
  | op {i σ} : IsStraight i → Exec (.op i) σ (opEff i σ) 1
  | seq {a b σ σ₁ σ₂ t₁ t₂} : Exec a σ σ₁ t₁ → Exec b σ₁ σ₂ t₂ → Exec (.seq a b) σ σ₂ (t₁ + t₂)
  | ifleT {r a b σ σ' t} : σ.regs r ≤ 0 → Exec a σ σ' t → Exec (.ifle r a b) σ σ' (t + 1)
  | ifleF {r a b σ σ' t} : ¬ σ.regs r ≤ 0 → Exec b σ σ' t → Exec (.ifle r a b) σ σ' (t + 2)
  | ifpleT {q q' a b σ σ' t} : σ.ptrs q ≤ σ.ptrs q' → Exec a σ σ' t →
      Exec (.ifple q q' a b) σ σ' (t + 1)
  | ifpleF {q q' a b σ σ' t} : ¬ σ.ptrs q ≤ σ.ptrs q' → Exec b σ σ' t →
      Exec (.ifple q q' a b) σ σ' (t + 2)
  | whileGtExit {r body σ} : σ.regs r ≤ 0 → Exec (.whileGt r body) σ σ 1
  | whileGtStep {r body σ σ₁ σ₂ t₁ t₂} : ¬ σ.regs r ≤ 0 → Exec body σ σ₁ t₁ →
      Exec (.whileGt r body) σ₁ σ₂ t₂ → Exec (.whileGt r body) σ σ₂ (t₁ + 2 + t₂)
  | whilePgtExit {q q' body σ} : σ.ptrs q ≤ σ.ptrs q' → Exec (.whilePgt q q' body) σ σ 1
  | whilePgtStep {q q' body σ σ₁ σ₂ t₁ t₂} : ¬ σ.ptrs q ≤ σ.ptrs q' → Exec body σ σ₁ t₁ →
      Exec (.whilePgt q q' body) σ₁ σ₂ t₂ → Exec (.whilePgt q q' body) σ σ₂ (t₁ + 2 + t₂)

/-! ### Layer 2: the list language -/

/-- A row of a list variable. -/
abbrev Row := ℕ → ℝ

/-- Real expressions over scalar variables (`v`), the current row (`col`) and the cursor
row (`col2`). Division is Lean-total (`x / 0 = 0`), as on the machine. -/
inductive Ex : Type
  | c (x : ℝ)
  | v (s : ℕ)
  | col (j : ℕ)
  | col2 (j : ℕ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)

/-- Value of an expression. -/
noncomputable def Ex.eval (sc : ℕ → ℝ) (r r2 : Row) : Ex → ℝ
  | .c x => x
  | .v s => sc s
  | .col j => r j
  | .col2 j => r2 j
  | .add a b => a.eval sc r r2 + b.eval sc r r2
  | .sub a b => a.eval sc r r2 - b.eval sc r r2
  | .mul a b => a.eval sc r r2 * b.eval sc r r2
  | .div a b => a.eval sc r r2 / b.eval sc r r2

/-- Row statements (bodies of scans). `ite e a b` runs `a` if `e ≤ 0`, else `b`;
`emit L es` appends the row `es` (padded with zeros) to list `L`; `next a b` advances the
cursor (making its row the current `col2` row) and runs `a`, or runs `b` if the cursor is
exhausted. -/
inductive RS : Type
  | skip
  | seq (a b : RS)
  | set (s : ℕ) (e : Ex)
  | ite (e : Ex) (a b : RS)
  | emit (L : ℕ) (es : List Ex)
  | next (a b : RS)

/-- Outer statements. `ite e a b` / `loop e body` test `e ≤ 0` (`loop` runs while `¬ e ≤ 0`).
`scan Y Z body` runs `body` on every row of `Y` in order (cursor on `Z` if given);
`scanLast Y m Z body` does so on the last `k` rows of `Y`, where `k` is the value of scalar `m`
(a natural number); `dropLast L m` removes the last `k` rows of `L`; `loadLP L d` appends the
rows `(A_i, b_i)` of the input `encodeLP A b` (with `d` columns) to `L`. -/
inductive OS : Type
  | skip
  | seq (a b : OS)
  | set (s : ℕ) (e : Ex)
  | ite (e : Ex) (a b : OS)
  | loop (e : Ex) (body : OS)
  | clear (L : ℕ)
  | scan (Y : ℕ) (Z : Option ℕ) (body : RS)
  | scanLast (Y : ℕ) (m : ℕ) (Z : Option ℕ) (body : RS)
  | dropLast (L : ℕ) (m : ℕ)
  | loadLP (L : ℕ) (d : ℕ)

/-- Environment: scalar variables and list variables. -/
structure Env where
  sc : ℕ → ℝ
  ls : ℕ → List Row

/-- The initial environment. -/
def Env.init : Env := ⟨fun _ => 0, fun _ => []⟩

/-- The row with entries `vals` followed by zeros. -/
def mkRow (vals : List ℝ) : Row := fun j => vals.getD j 0

/-- State inside a scan. -/
structure RSt where
  sc : ℕ → ℝ
  out : ℕ → List Row
  cur : List Row
  r2 : Row

/-- Running a row statement on the current row `r`. -/
noncomputable def RS.run (r : Row) : RS → RSt → RSt
  | .skip, st => st
  | .seq a b, st => b.run r (a.run r st)
  | .set s e, st => { st with sc := Function.update st.sc s (e.eval st.sc r st.r2) }
  | .ite e a b, st => if e.eval st.sc r st.r2 ≤ 0 then a.run r st else b.run r st
  | .emit L es, st =>
      { st with out := Function.update st.out L (st.out L ++ [mkRow (es.map (Ex.eval st.sc r st.r2))]) }
  | .next a b, st =>
      match st.cur with
      | h :: t => a.run r { st with cur := t, r2 := h }
      | [] => b.run r st

/-- Effect of a scan over `rows` with optional cursor list `Z`. -/
noncomputable def scanEnv (E : Env) (Z : Option ℕ) (body : RS) (rows : List Row) : Env :=
  let st0 : RSt := ⟨E.sc, E.ls, (match Z with | none => [] | some z => E.ls z), fun _ => 0⟩
  let st := rows.foldl (fun st r => body.run r st) st0
  ⟨st.sc, st.out⟩

/-- Rows `(A_i, b_i)` read from an input memory in the `encodeLP` layout with `n` rows and
`d` columns: entry `j < d` is cell `2 + i d + j`, entry `d` is cell `2 + n d + i`. -/
noncomputable def lpRows (inp : ℤ → ℝ) (n d : ℕ) : List Row :=
  (List.range n).map fun (i : ℕ) =>
    mkRow ((List.range (d + 1)).map fun (j : ℕ) =>
      if j < d then inp (2 + (i : ℤ) * (d : ℤ) + (j : ℤ)) else inp (2 + (n : ℤ) * (d : ℤ) + (i : ℤ)))

/-- Value of an outer expression (no row access). -/
noncomputable def Ex.evalO (sc : ℕ → ℝ) (e : Ex) : ℝ := e.eval sc (fun _ => 0) (fun _ => 0)

/-- Big-step semantics of outer statements on input memory `inp`, with abstract cost. -/
inductive LExec (inp : ℤ → ℝ) : OS → Env → Env → ℕ → Prop
  | skip {E} : LExec inp .skip E E 1
  | seq {a b E E₁ E₂ c₁ c₂} : LExec inp a E E₁ c₁ → LExec inp b E₁ E₂ c₂ →
      LExec inp (.seq a b) E E₂ (c₁ + c₂)
  | set {s e E} : LExec inp (.set s e) E ⟨Function.update E.sc s (e.evalO E.sc), E.ls⟩ 1
  | iteT {e a b E E' c} : e.evalO E.sc ≤ 0 → LExec inp a E E' c → LExec inp (.ite e a b) E E' (c + 1)
  | iteF {e a b E E' c} : ¬ e.evalO E.sc ≤ 0 → LExec inp b E E' c →
      LExec inp (.ite e a b) E E' (c + 1)
  | loopExit {e body E} : e.evalO E.sc ≤ 0 → LExec inp (.loop e body) E E 1
  | loopStep {e body E E₁ E₂ c₁ c₂} : ¬ e.evalO E.sc ≤ 0 → LExec inp body E E₁ c₁ →
      LExec inp (.loop e body) E₁ E₂ c₂ → LExec inp (.loop e body) E E₂ (c₁ + c₂ + 1)
  | clear {L E} : LExec inp (.clear L) E ⟨E.sc, Function.update E.ls L []⟩ 1
  | scan {Y Z body E} : LExec inp (.scan Y Z body) E (scanEnv E Z body (E.ls Y))
      ((E.ls Y).length + 1)
  | scanLast {Y m Z body E} (k : ℕ) : E.sc m = (k : ℝ) → k ≤ (E.ls Y).length →
      LExec inp (.scanLast Y m Z body) E (scanEnv E Z body ((E.ls Y).drop ((E.ls Y).length - k)))
        (k + 1)
  | dropLast {L m E} (k : ℕ) : E.sc m = (k : ℝ) → k ≤ (E.ls L).length →
      LExec inp (.dropLast L m) E
        ⟨E.sc, Function.update E.ls L ((E.ls L).take ((E.ls L).length - k))⟩ (k + 1)
  | loadLP {L d E} (n : ℕ) : inp 0 = (n : ℝ) →
      LExec inp (.loadLP L d) E ⟨E.sc, Function.update E.ls L (E.ls L ++ lpRows inp n d)⟩ (n + 1)

/-! ### Well-formedness -/

/-- The expression does not access rows. -/
def Ex.noCol : Ex → Prop
  | .c _ => True
  | .v _ => True
  | .col _ => False
  | .col2 _ => False
  | .add a b => a.noCol ∧ b.noCol
  | .sub a b => a.noCol ∧ b.noCol
  | .mul a b => a.noCol ∧ b.noCol
  | .div a b => a.noCol ∧ b.noCol

/-- Row accesses of the expression are below `W`. -/
def Ex.colLt (W : ℕ) : Ex → Prop
  | .c _ => True
  | .v _ => True
  | .col j => j < W
  | .col2 j => j < W
  | .add a b => a.colLt W ∧ b.colLt W
  | .sub a b => a.colLt W ∧ b.colLt W
  | .mul a b => a.colLt W ∧ b.colLt W
  | .div a b => a.colLt W ∧ b.colLt W

/-- Well-formed scan body for a scan of `Y` with cursor `Z`: emits go to existing lists other
than `Y` and `Z`, emitted rows have at most `W` entries, row accesses are below `W`. -/
def RS.wf (W V Y : ℕ) (Z : Option ℕ) : RS → Prop
  | .skip => True
  | .seq a b => a.wf W V Y Z ∧ b.wf W V Y Z
  | .set _ e => e.colLt W
  | .ite e a b => e.colLt W ∧ a.wf W V Y Z ∧ b.wf W V Y Z
  | .emit L es => L < V ∧ L ≠ Y ∧ Z ≠ some L ∧ es.length ≤ W ∧ ∀ e ∈ es, e.colLt W
  | .next a b => a.wf W V Y Z ∧ b.wf W V Y Z

/-- Well-formed outer statement for row width `W` and `V` list variables. -/
def OS.wf (W V : ℕ) : OS → Prop
  | .skip => True
  | .seq a b => a.wf W V ∧ b.wf W V
  | .set _ e => e.noCol
  | .ite e a b => e.noCol ∧ a.wf W V ∧ b.wf W V
  | .loop e body => e.noCol ∧ body.wf W V
  | .clear L => L < V
  | .scan Y Z body => Y < V ∧ (∀ z, Z = some z → z < V) ∧ body.wf W V Y Z
  | .scanLast Y _ Z body => Y < V ∧ (∀ z, Z = some z → z < V) ∧ body.wf W V Y Z
  | .dropLast L _ => L < V
  | .loadLP L d => L < V ∧ d + 1 ≤ W

/-! ### Compilation of the list language -/

/-- Register of entry `j` of the current row. -/
def rR1 (j : ℕ) : ℕ := 4 * j
/-- Register of entry `j` of the cursor row. -/
def rR2 (j : ℕ) : ℕ := 4 * j + 1
/-- Register of scalar variable `s`. -/
def rS (s : ℕ) : ℕ := 4 * s + 2
/-- Temporary register `t`. -/
def rT (t : ℕ) : ℕ := 4 * t + 3

/-- Pointer: base of the current scanned row. -/
def pRow : ℕ := 1
/-- Pointer: base of the next cursor row. -/
def pCur : ℕ := 2
/-- Pointer: address temporary. -/
def pAdr : ℕ := 3
/-- Pointer: input matrix reader. -/
def pA : ℕ := 5
/-- Pointer: input right-hand-side reader. -/
def pB : ℕ := 6
/-- Pointer: end of list `L` (base of its first free row). -/
def pEnd (L : ℕ) : ℕ := 8 + L

/-- Value of expression `e` into temporary `t` (uses temporaries `≥ t`). -/
def cEx : Ex → ℕ → Stmt
  | .c x, t => .op (.const (rT t) x)
  | .v s, t => copyReg (rT t) (rS s)
  | .col j, t => copyReg (rT t) (rR1 j)
  | .col2 j, t => copyReg (rT t) (rR2 j)
  | .add a b, t => seqs [cEx a t, cEx b (t + 1), .op (.add (rT t) (rT t) (rT (t + 1)))]
  | .sub a b, t => seqs [cEx a t, cEx b (t + 1), .op (.sub (rT t) (rT t) (rT (t + 1)))]
  | .mul a b, t => seqs [cEx a t, cEx b (t + 1), .op (.mul (rT t) (rT t) (rT (t + 1)))]
  | .div a b, t => seqs [cEx a t, cEx b (t + 1), .op (.div (rT t) (rT t) (rT (t + 1)))]

/-- `pAdr := ptrs q + off`. -/
def setAdr (q off : ℕ) : Stmt := seq (.op (.pcopy pAdr q)) (rep off (.op (.pinc pAdr)))

/-- Load the `W` entries of the row of list `Y` whose base is in pointer `q` into the
registers `dst 0, …, dst (W-1)`. -/
def loadRow (W _V : ℕ) (q Y : ℕ) (dst : ℕ → ℕ) : Stmt :=
  seqs ((List.range W).map fun j => seq (setAdr q (W * Y + j)) (.op (.load (dst j) pAdr)))

/-- Append the row `es` (padded with zeros to `W` entries) to list `L`. -/
def emitCode (W V : ℕ) (L : ℕ) (es : List Ex) : Stmt :=
  seq (seqs ((List.range W).map fun j =>
      seqs [cEx (es.getD j (.c 0)) 0, setAdr (pEnd L) (W * L + j), .op (.store pAdr (rT 0))]))
    (rep (W * V) (.op (.pdec (pEnd L))))

/-- Compilation of a row statement inside a scan of `Y` with cursor `Z`. -/
def cRS (W V Y : ℕ) (Z : Option ℕ) : RS → Stmt
  | .skip => .skip
  | .seq a b => seq (cRS W V Y Z a) (cRS W V Y Z b)
  | .set s e => seq (cEx e 0) (copyReg (rS s) (rT 0))
  | .ite e a b => seq (cEx e 0) (.ifle (rT 0) (cRS W V Y Z a) (cRS W V Y Z b))
  | .emit L es => emitCode W V L es
  | .next a b =>
      match Z with
      | none => cRS W V Y Z b
      | some z => .ifple pCur (pEnd z) (cRS W V Y Z b)
          (seqs [loadRow W V pCur z rR2, rep (W * V) (.op (.pdec pCur)), cRS W V Y Z a])

/-- Zero the cursor-row registers and position the cursor at the first row of `Z`. -/
def scanInit (W V : ℕ) (Z : Option ℕ) : Stmt :=
  seq (seqs ((List.range W).map fun j => .op (.const (rR2 j) 0)))
    (match Z with
     | none => .skip
     | some _ => .op (.pset pCur (-((W * V : ℕ) : ℤ))))

/-- The scan loop from the row whose base is in `pRow` to the end of `Y`. -/
def scanLoop (W V Y : ℕ) (Z : Option ℕ) (body : RS) : Stmt :=
  .whilePgt pRow (pEnd Y)
    (seqs [loadRow W V pRow Y rR1, cRS W V Y Z body, rep (W * V) (.op (.pdec pRow))])

/-- `rT 0 := regs src`, `rT 1 := 1`, then `k` times (with `k = regs src`) run `s`. -/
def countDown (src : ℕ) (s : Stmt) : Stmt :=
  seqs [copyReg (rT 0) src, .op (.const (rT 1) 1),
    .whileGt (rT 0) (seq (.op (.sub (rT 0) (rT 0) (rT 1))) s)]

/-- Load `n` input rows `(A_i, b_i)` with `d` columns into list `L`. -/
def loadCode (W V : ℕ) (L d : ℕ) : Stmt :=
  seqs [.op (.pset pAdr 0), .op (.load (rT 2) pAdr), .op (.pset pA 2), .op (.pset pB 2),
    countDown (rT 2) (rep d (.op (.pinc pB))),
    copyReg (rT 5) (rT 2), .op (.const (rT 6) 1),
    .whileGt (rT 5)
      (seqs [.op (.sub (rT 5) (rT 5) (rT 6)),
        seqs ((List.range d).map fun j => seq (.op (.load (rR1 j) pA)) (.op (.pinc pA))),
        .op (.load (rR1 d) pB), .op (.pinc pB),
        emitCode W V L ((List.range (d + 1)).map Ex.col)])]

/-- Compilation of an outer statement. -/
def cOS (W V : ℕ) : OS → Stmt
  | .skip => .skip
  | .seq a b => seq (cOS W V a) (cOS W V b)
  | .set s e => seq (cEx e 0) (copyReg (rS s) (rT 0))
  | .ite e a b => seq (cEx e 0) (.ifle (rT 0) (cOS W V a) (cOS W V b))
  | .loop e body => seq (cEx e 0) (.whileGt (rT 0) (seq (cOS W V body) (cEx e 0)))
  | .clear L => .op (.pset (pEnd L) (-((W * V : ℕ) : ℤ)))
  | .scan Y Z body =>
      seqs [scanInit W V Z, .op (.pset pRow (-((W * V : ℕ) : ℤ))), scanLoop W V Y Z body]
  | .scanLast Y m Z body =>
      seqs [scanInit W V Z, .op (.pcopy pRow (pEnd Y)),
        countDown (rS m) (rep (W * V) (.op (.pinc pRow))), scanLoop W V Y Z body]
  | .dropLast L m => countDown (rS m) (rep (W * V) (.op (.pinc (pEnd L))))
  | .loadLP L d => loadCode W V L d

/-- Initialise all list variables `L < V` to the empty list. -/
def prologue (W V : ℕ) : Stmt :=
  seqs ((List.range V).map fun L => .op (.pset (pEnd L) (-((W * V : ℕ) : ℤ))))

/-- The machine program of an outer statement: run it from the empty environment, then
accept iff scalar `0` is positive. -/
def mainProgram (W V : ℕ) (P : OS) : RAMProgram :=
  let s := seq (prologue W V) (cOS W V P)
  s.compile 0 ++ [RAMInstr.jle (rS 0) (s.len + 2), RAMInstr.accept, RAMInstr.reject]

end MegiddoLP.LL


