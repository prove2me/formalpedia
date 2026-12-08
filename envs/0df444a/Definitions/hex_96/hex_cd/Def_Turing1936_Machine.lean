-- Prove2me | Definitions.hex_96.hex_cd.Def_Turing1936_Machine
-- name    : Turing1936_Machine
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:14.060313+00:00
-- url     : https://prove2.me/theorems/96cdb15b-484e-509e-99a3-d62cd8659198
-- title:
--   Automatic machines in standard form, computed sequences, computable sequences and numbers, S.D and D.N, input tapes and decision machines
-- statement:
--   Turing's a-machines (§§1–2, 5) and the notions built on them.
--
--   * A **machine** is a table in standard form (§5): a finite list of lines $q_iS_jS_kXq_m$ ($X\in\{L,R,N\}$; in m-configuration $q_i$ scanning $S_j$, print $S_k$, move, go to $q_m$), $i,m\ge1$, at most one line for each pair $(q_i,S_j)$. Symbols are numbers: $S_0$ blank, $S_1=0$, $S_2=1$.
--   * The tape squares are numbered $0,1,2,\dots$; the machine starts in $q_1$ on square $0$. A complete configuration is (scanned square, tape, m-configuration); a pair without a line, or a left move on square $0$, is no possible move. A line **prints** $S_k$ when $S_k\neq S_j$.
--   * The **figures** printed ($S_1\mapsto0$, $S_2\mapsto1$), in order, form the sequence computed; a machine is **circle-free** if, started on a blank tape, it prints infinitely many figures. A sequence is **computable** if computed by a circle-free machine; a real number is **computable** if it differs by an integer from $\sum_k s_k2^{-(k+1)}$ for a computable sequence $s$.
--   * The **standard description** (S.D) writes each line as $DA^iDC^jDC^kXDA^m;$; the **description number** (D.N) replaces $A,C,D,L,R,N,;$ by $1,\dots,7$. $n$ is **satisfactory** if it is the D.N of a circle-free machine; $\beta_n$ is the number computed by $M(n)$.
--   * The **input tape** of §7 bears $e$ on square 0, $e$ on square 1, a word on the F-squares $2,4,6,\dots$ and `::` after it. A machine **decides** a property of inputs if, started on the tape of each input's word, it eventually prints a verdict $s$ or $u$, the first one being $s$ exactly when the property holds (§8).
--
--   **Formalization Note** The tape is one-way (ℕ-indexed): §11 numbers the squares $u,u',u'',\dots$ from the start square; the paper does not fix a left end. The notion of computable sequence is unaffected.
-- source:
--   Turing, Proc. London Math. Soc. (2) 42 (1937) 230–265 and (2) 43 (1937) 544–546; §§1–2, 5–8, pp. 231–248

import Mathlib

/-!
# Turing's automatic machines, computable sequences and numbers, S.D. and D.N.

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937), §§1–2 (pp. 231–233), §5 (pp. 239–241), §§6–7
(pp. 241–243), §8 (pp. 246–248).

Conventions (all fixed once here and used by every item of the mission):

* **Symbols** are natural numbers: `S₀ = 0` is the blank, `S₁ = 1` is the figure `0`,
  `S₂ = 2` is the figure `1` (§5, p. 240); every other symbol is a symbol "of the second kind".
* **m-configurations** are natural numbers `i ≥ 1` (`qᵢ`); `q₁` is the initial m-configuration.
* **Table in standard form** (§5): a finite list of lines `qᵢ Sⱼ Sₖ X qₘ`, `X ∈ {L, R, N}`
  (forms (N1)–(N3)); an a-machine has at most one line for each pair `(qᵢ, Sⱼ)` (its motion is
  completely determined by the configuration, §2). A pair without a line has no possible move.
* **Tape**: squares are indexed by `ℕ`; the machine starts scanning square `0` in `q₁`
  (in §11 the squares are `u, u′, u″, …` and the machine starts on `u`). A left move on
  square `0` is no possible move.
* **Printing**: a line `qᵢ Sⱼ Sₖ X qₘ` prints `Sₖ` when `Sₖ ≠ Sⱼ`; a line `PSⱼ` that rewrites the
  scanned symbol is not a print (§5 writes "no printing" as `PSⱼ`).
* The **sequence computed** is the sequence of figures printed, in order (§2).
-/

namespace Turing1936

/-- The movement part of a standard-form line (§5): left, right, or no movement. -/
inductive Move
  | L
  | R
  | N
  deriving DecidableEq, Repr

/-- A line `qᵢ Sⱼ Sₖ X qₘ` of a table in standard form (§5, forms (N1)–(N3)): in m-configuration
`qᵢ` scanning `Sⱼ`, print `Sₖ`, move `X`, go to `qₘ`. -/
structure Line where
  i : ℕ
  j : ℕ
  k : ℕ
  X : Move
  m : ℕ
  deriving DecidableEq, Repr

/-- An a-machine given by its table in standard form (§5): a finite list of lines, whose
m-configurations are `q₁, q₂, …` (indices `≥ 1`), with at most one line per configuration
`(qᵢ, Sⱼ)` (§2: the motion is completely determined by the configuration). The order of the
lines matters only for the standard description. -/
structure Machine where
  lines : List Line
  states_pos : ∀ l ∈ lines, 1 ≤ l.i ∧ 1 ≤ l.m
  deterministic : lines.Pairwise (fun a b => (a.i, a.j) ≠ (b.i, b.j))

/-- A complete configuration (§2): the number of the scanned square, the complete sequence of
symbols on the tape, and the m-configuration. -/
structure Config where
  pos : ℕ
  tape : ℕ → ℕ
  state : ℕ

/-- The configuration of a machine started on the tape `tape` (§2: in the initial
m-configuration `q₁`, scanning square `0`). -/
def Config.start (tape : ℕ → ℕ) : Config := ⟨0, tape, 1⟩

/-- The blank tape (every square bears `S₀`). -/
def blankTape : ℕ → ℕ := fun _ => 0

namespace Machine

/-- The line of the table for the configuration `(qᵢ, Sⱼ)`, if any. -/
def lookup (M : Machine) (i j : ℕ) : Option Line :=
  M.lines.find? (fun l => l.i == i && l.j == j)

/-- One move of the machine (§2). `none` when there is no possible move: no line for the
configuration, or a left move from square `0`. -/
def step (M : Machine) (c : Config) : Option (Line × Config) :=
  match M.lookup c.state (c.tape c.pos) with
  | none => none
  | some l =>
    let tape' := Function.update c.tape c.pos l.k
    match l.X with
    | Move.L => if c.pos = 0 then none else some (l, ⟨c.pos - 1, tape', l.m⟩)
    | Move.R => some (l, ⟨c.pos + 1, tape', l.m⟩)
    | Move.N => some (l, ⟨c.pos, tape', l.m⟩)

/-- The `n`-th complete configuration of the run started at `c` (`none` if the machine has
stopped before making `n` moves). -/
def run (M : Machine) (c : Config) : ℕ → Option Config
  | 0 => some c
  | n + 1 => (M.run c n).bind (fun d => (M.step d).map Prod.snd)

/-- The symbol printed in the `n`-th move (from the `n`-th to the `(n+1)`-th complete
configuration), if that move exists and prints (§5: `Sₖ` with `Sₖ ≠ Sⱼ`). -/
def printed (M : Machine) (c : Config) (n : ℕ) : Option ℕ :=
  match M.run c n with
  | none => none
  | some d =>
    match M.step d with
    | none => none
    | some (l, _) => if l.k ≠ l.j then some l.k else none

/-- The symbols printed in the first `t` moves, in order. -/
def printedUpTo (M : Machine) (c : Config) (t : ℕ) : List ℕ :=
  (List.range t).filterMap (M.printed c)

/-- The figures (symbols of the first kind: `S₁ = 0 ↦ false`, `S₂ = 1 ↦ true`) printed in the
first `t` moves, in order (§2). -/
def figuresUpTo (M : Machine) (c : Config) (t : ℕ) : List Bool :=
  (M.printedUpTo c t).filterMap (fun s => if s = 1 then some false else
    if s = 2 then some true else none)

/-- The machine started at `c` prints infinitely many figures. -/
def CircleFreeFrom (M : Machine) (c : Config) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, n < (M.figuresUpTo c t).length

/-- Circle-free machine (§2, p. 233): supplied with a blank tape, it writes down infinitely
many symbols of the first kind. Otherwise it is circular. -/
def CircleFree (M : Machine) : Prop := M.CircleFreeFrom (Config.start blankTape)

/-- Started at `c`, the machine computes the infinite sequence `s` of figures
(`s 0` is the first figure, `true` stands for `1`). -/
def ComputesFrom (M : Machine) (c : Config) (s : ℕ → Bool) : Prop :=
  M.CircleFreeFrom c ∧
    ∀ k : ℕ, ∃ t : ℕ, ∃ h : k < (M.figuresUpTo c t).length, (M.figuresUpTo c t)[k] = s k

/-- The sequence computed by the machine (§2): supplied with a blank tape and started in `q₁`,
it computes the infinite sequence `s`. -/
def Computes (M : Machine) (s : ℕ → Bool) : Prop := M.ComputesFrom (Config.start blankTape) s

/-- Two runs print the same (finite or infinite) sequence of figures. -/
def SameFigures (M : Machine) (c : Config) (M' : Machine) (c' : Config) : Prop :=
  (∀ t, ∃ t', M.figuresUpTo c t <+: M'.figuresUpTo c' t') ∧
    (∀ t', ∃ t, M'.figuresUpTo c' t' <+: M.figuresUpTo c t)

/-- The machine started at `c` ever prints the symbol `σ`. -/
def EverPrintsFrom (M : Machine) (c : Config) (σ : ℕ) : Prop :=
  ∃ n, M.printed c n = some σ

/-- The machine, started on a blank tape, ever prints `0` (the symbol `S₁`, §8 p. 248). -/
def EverPrintsZero (M : Machine) : Prop := M.EverPrintsFrom (Config.start blankTape) 1

/-- `S₁` (the figure `0`) appears on the tape in some complete configuration of `M` started on a
blank tape (§11, p. 260). -/
def ZeroAppearsOnTape (M : Machine) : Prop :=
  ∃ n d r, M.run (Config.start blankTape) n = some d ∧ d.tape r = 1

end Machine

/-! ### Computable sequences and numbers (§2, p. 233) -/

/-- The value of a binary sequence prefaced by a binary point: `Σ sₖ 2^{-(k+1)}`. -/
noncomputable def binVal (s : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, (if s k then (1 : ℝ) else 0) / 2 ^ (k + 1)

/-- A computable sequence (§2): one computed by a circle-free machine. -/
def ComputableSeq (s : ℕ → Bool) : Prop := ∃ M : Machine, M.Computes s

/-- A computable number (§2): it differs by an integer from the number computed by a
circle-free machine. -/
def ComputableNumber (x : ℝ) : Prop :=
  ∃ s : ℕ → Bool, ComputableSeq s ∧ ∃ z : ℤ, x = (z : ℝ) + binVal s

/-! ### Standard description and description number (§5, pp. 240–241) -/

/-- The letters used on the tapes of this paper: those of the standard description
(`A, C, D, L, R, N, ;`), the marks `e` and `::` of the universal machine's tape (§7), the letter
`F` of the modified theorem (iii) (§10, p. 258), the verdicts `s`, `u` of §8, and the letters of
the systematic notation of the functional calculus (see `Def_Turing1936_Calculus`). -/
inductive Letter
  | A | C | D | L | R | N | semi
  | e | dcolon | F | s | u
  /-- formula notation: individual variable mark `x`, prime `′`, predicate mark `P`,
  argument-list end `)`, negation `-`, conjunction `&`, disjunction `∨`, implication `→`,
  universal quantor `∀`, existential quantor `∃`, and the separator `:` of listed formulae. -/
  | fx | fprime | fP | fclose | fneg | fand | for_ | fimp | fall | fex | fsep
  deriving DecidableEq, Repr

/-- The fixed symbol index of each letter (all `≥ 3`, so distinct from the blank and the
figures). -/
def Letter.code : Letter → ℕ
  | .A => 3 | .C => 4 | .D => 5 | .L => 6 | .R => 7 | .N => 8 | .semi => 9
  | .e => 10 | .dcolon => 11 | .F => 12 | .s => 13 | .u => 14
  | .fx => 15 | .fprime => 16 | .fP => 17 | .fclose => 18 | .fneg => 19 | .fand => 20
  | .for_ => 21 | .fimp => 22 | .fall => 23 | .fex => 24 | .fsep => 25

/-- The S.D of one line `qᵢ Sⱼ Sₖ X qₘ`: `D Aⁱ D Cʲ D Cᵏ X D Aᵐ ;` (§5). -/
def Line.sd (l : Line) : List Letter :=
  [Letter.D] ++ List.replicate l.i Letter.A ++ [Letter.D] ++ List.replicate l.j Letter.C ++
    [Letter.D] ++ List.replicate l.k Letter.C ++
    [match l.X with | Move.L => Letter.L | Move.R => Letter.R | Move.N => Letter.N] ++
    [Letter.D] ++ List.replicate l.m Letter.A ++ [Letter.semi]

/-- The standard description (S.D) of a machine (§5): the S.D's of its lines, each followed by
a semicolon. -/
def Machine.sd (M : Machine) : List Letter := M.lines.flatMap Line.sd

/-- The digit of each S.D letter (§5): `A ↦ 1, C ↦ 2, D ↦ 3, L ↦ 4, R ↦ 5, N ↦ 6, ; ↦ 7`. -/
def Letter.digit : Letter → ℕ
  | .A => 1 | .C => 2 | .D => 3 | .L => 4 | .R => 5 | .N => 6 | .semi => 7
  | _ => 0

/-- The description number (D.N) of a machine (§5): the integer whose decimal numeral is the
S.D with the letters replaced by their digits. -/
def Machine.dn (M : Machine) : ℕ := Nat.ofDigits 10 (M.sd.map Letter.digit).reverse

/-- `n` is a satisfactory number (§5, p. 241): the D.N of a circle-free machine. -/
def Satisfactory (n : ℕ) : Prop := ∃ M : Machine, M.dn = n ∧ M.CircleFree

/-- The sequence computed by `M(n)`, the machine whose D.N is `n` (§5), when `n` is
satisfactory (the constant `false` sequence otherwise; that value is never used). -/
noncomputable def dnSeq (n : ℕ) : ℕ → Bool :=
  haveI := Classical.propDecidable
  if h : ∃ M : Machine, M.dn = n ∧ M.CircleFree then
    (fun k => if hk : ∃ s : ℕ → Bool, h.choose.Computes s then hk.choose k else false)
  else fun _ => false

/-- The number `βₙ` computed by `M(n)` (§10, p. 254). -/
noncomputable def betaN (n : ℕ) : ℝ := binVal (dnSeq n)

/-! ### Tapes bearing an input, and decision machines (§§7–8) -/

/-- The tape bearing `e` on the first F-square (square `0`), `e` on the next E-square
(square `1`), and then the letters of `w` on the F-squares `2, 4, 6, …`; all other squares
blank (the tape of the modified theorem (iii), §10 p. 258, with `w = F…F`). -/
def lettersTape (w : List Letter) : ℕ → ℕ := fun r =>
  if r = 0 ∨ r = 1 then Letter.e.code
  else if r % 2 = 0 then
    (if h : r / 2 - 1 < w.length then (w.get ⟨r / 2 - 1, h⟩).code else 0)
  else 0

/-- The tape of §7 (p. 243) bearing a word `w`: `e` on an F-square (square `0`), `e` on the next
E-square (square `1`), then the letters of `w` on the F-squares `2, 4, 6, …`, followed by `::`
(a single symbol) on the next F-square; all other squares blank. -/
def inputTape (w : List Letter) : ℕ → ℕ := fun r =>
  if r = 2 * (w.length + 1) then Letter.dcolon.code else lettersTape w r

/-- The machine `D`, started (in `q₁`, on square `0`) on the tape bearing `w`, eventually
prints a verdict — one of the symbols `s` (yes) and `u` (no) — and the first verdict it prints
is `s` exactly when `P` holds (§8, p. 247: "mark the S.D with the symbol `u` … `s`"). -/
def VerdictIs (D : Machine) (w : List Letter) (P : Prop) : Prop :=
  ∃ n v, D.printed (Config.start (inputTape w)) n = some v ∧
    (v = Letter.s.code ∨ v = Letter.u.code) ∧
    (∀ n' < n, D.printed (Config.start (inputTape w)) n' ≠ some Letter.s.code ∧
      D.printed (Config.start (inputTape w)) n' ≠ some Letter.u.code) ∧
    (v = Letter.s.code ↔ P)

/-- `D` decides the property `P` of inputs `a : α`, each supplied to `D` written as the word
`enc a` (§8: "there is a general process for determining …" read as "there is a machine which
will determine …", p. 248): for every input, `D` reaches a verdict and the verdict is correct. -/
def Decides {α : Type*} (D : Machine) (enc : α → List Letter) (P : α → Prop) : Prop :=
  ∀ a : α, VerdictIs D (enc a) (P a)

end Turing1936


