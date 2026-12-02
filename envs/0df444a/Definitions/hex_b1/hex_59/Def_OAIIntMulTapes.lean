-- Prove2me | Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
-- name    : OAIIntMulTapes
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T21:57:40.021179+00:00
-- url     : https://prove2.me/theorems/b15952d6-6e07-58f4-906b-9409e03c0a8c
-- title:
--   Integer multiplication on tapes: the two bounds, choice machines and achievable exponents (OpenAI's challenge definitions)
-- statement:
--   The definitions of OpenAI's comparator challenges `lean/ComparatorChallenges/NearSquareRootMultiplication.lean` and `lean/ComparatorChallenges/MultitapeWeakETH.lean` (openai/math, result family 379 (and 109)) that the mission's statements use, apart from those on satisfiability. The text of each definition is OpenAI's; `import Mathlib` is narrowed to the modules used, and each declaration elaborates to the same term. The tape model (a transition rule, `TM.advance`, `Trace`, `TM.whole`, `bitValue`) is the published `Def_OAIIntMulTapeModel`.
--
--   The paper sets out the model on p. 2: “Both theorems use a fixed finite number of one-dimensional tapes, a fixed finite alphabet, and one head per tape. Each step reads or writes at the heads and moves each head by at most one cell. The operands are nonnegative integers given in binary, high bits first, with a delimiter between them. The inputs and outputs occupy prescribed contiguous tape intervals, one bit per cell. Leading zeros are allowed, and multiplication returns the full $2n$-bit product. Space counts the cells ever visited, including temporary work tapes. All logarithms are to base two.”
--
--   The two theorems and the sense of the upper bound are stated on pp. 1 and 2. Theorem 1.1: “There is a deterministic multitape Turing machine that computes the full product of two $n$-bit integers in worst-case time at most $n(1 + \log n)^{1/2+o(1)}$, visiting $O(n)$ tape cells.” Theorem 1.2: “Assume variable-count Weak ETH. For every deterministic multitape machine that multiplies exactly there are constants $c > 0$ and $n_0$ such that, for each $n \ge n_0$, some pair of $n$-bit operands requires at least $c\,n\sqrt{\log n}$ steps.” On p. 2: “The upper bound in Theorem 1.1 means that the same machine takes $O_\epsilon(n(1+\log n)^{1/2+\epsilon})$ time for every fixed $\epsilon > 0$. Whether $O(n\sqrt{\log n})$ time is attainable remains open. Theorem 1.2 is a statement at every sufficiently large length, with constants that may depend on the machine.”
--
--   **Operands and resources** (namespace `NearSquareRoot`). `initialConfig` puts every head at cell 0 and loads the input tape with the bits of $x$, a separator symbol and the bits of $y$; the other tapes are blank. `VisitsAtMost m init t s` says that the pairs (tape, head position) occurring in the first $t$ steps, over all tapes, lie in a set of at most $s$ pairs. `haltingTimes` is the set of halting times over all pairs of inputs of length $n$. `logScale n` is $1+\ln n$, with the natural logarithm.
--
--   **The upper bound** (`UniformWorstCaseSpec`). There are finite sets of symbols, states and tape names, one deterministic rule, a function $W$ and a constant $S$ such that: for a sequence $\delta_n \to 0$, eventually $W(n) \le n(1+\ln n)^{1/2+\delta_n}$; for every $n>0$, $W(n)$ is the greatest halting time over inputs of length $n$; and for every $n>0$ and all $x,y$ of length $n$ the machine halts with exactly a word $z$ of length $2n$ on the output tape, where $z$ has value the product of the values of $x$ and $y$ (most significant bit first), having visited at most $S n$ cells.
--
--   **Choice machines** (namespace `MultitapeWeakETH`). A `Word n` is a map from $\{0,\dots,n-1\}$ to bits, entry 0 the most significant. `lowProduct x y` is the product modulo $2^n$ as such a word, and `errors` is the number of positions where two words differ. A `Machine` has finitely many symbols, states and tapes, a finite nonempty set of choices with one transition rule for each, a set of accepting states, an output tape with an output offset for each length $n$, and optionally an `InputLayout`: for each $n$ an arbitrary starting configuration, independent of the inputs, into which $x$ and $y$ are written on two non-overlapping intervals. Without a layout the machine starts in `initialConfig`. A `run` applies the rule named by the $t$-th choice at step $t$. `timely M T seed x y out` says that within $T$ steps the run under the choices `seed` reaches a configuration that is halted for the next chosen rule, in an accepting state, with `out` written on the output interval. The paper allows initial data in its transposition theorem, p. 38: “The initial machine configuration may include auxiliary data fixed independently of the matrix.”
--
--   **Densities and lower bounds.** `density` is the fraction of pairs of words of length $n$ satisfying a property. `accurateDensity M n T seed` is the fraction of pairs for which some timely output has at most $n/100$ errors against the low product. A `CoinLaw` is a probability distribution on choice sequences of length $T+1$, and `success` the average of the accurate density under it. `Sound` says that every timely output equals the low product, and `nondetDensity` is the fraction of pairs with some choice sequence producing a timely output. With `threshold n` $= 2^{-n/100}$ and `scale n` $= n\sqrt{\log_2 n}$, `LowerBound event` says that there are $c>0$ and $n_0$ with $c \cdot \mathrm{scale}(n) \le T$ whenever $n \ge n_0$ and `event n T` holds. `MainStatement` says, for every machine $M$: the lower bound holds for the property that some coin law has success at least $2^{-n/100}$ at deadline $T$; and if $M$ is sound, it holds for the property that the nondeterministic density at deadline $T$ is at least $2^{-n/100}$.
--
--   **The exponent.** `ExactClock W` says that one deterministic rule, for every $n>0$ and all words of length $n$, halts within $W(n)$ steps with exactly the full $2n$-bit product on the output tape. `Achievable r` says that some such $W$ satisfies $W(n) \le C\,n(1+\ln n)^{r}$ for a constant $C>0$ and all large $n$. On p. 1 the abstract reads: “Under this hypothesis the optimal logarithmic exponent is therefore 1/2.” The challenge reads the optimal exponent as the greatest lower bound of the achievable ones.
--
--   **Where the definitions differ from the print.** `logScale` and the upper bound use the natural logarithm where the paper takes base two. Choice machines, coin laws, the low product with $n/100$ errors and the threshold $2^{-n/100}$ do not occur in Theorem 1.2, which concerns deterministic machines that multiply exactly; no definition or statement of the mission states that deterministic exact case separately (a deterministic machine is a `Machine` with a single choice). An `InputLayout` and the output offset of a `Machine` are arbitrary functions of $n$, with no computability condition, so a machine may carry data depending on the length; Theorem 1.2 mentions no such data.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf, p. 1-2, §1 (the machines, the operands, the two bounds and the optimal exponent); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean (result families 379 and 109), Apache License 2.0 and Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean (result families 379 and 109), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Topology.Order.Real
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel

namespace OAI.Computability

namespace NearSquareRoot

open IntegerMultiplication Filter
open scoped Topology

noncomputable def initialConfig {A Q I : Type} (start : Q) (inp : I) (bit : Bool → A)
    (sep blank : A) (x y : List Bool) : TM.Config A Q I := by
  classical
  exact ⟨start, fun i => TM.Tape.loaded blank
    (if i = inp then x.map bit ++ [sep] ++ y.map bit else [])⟩

def VisitsAtMost {A Q I : Type} (m : TM.Rule A Q I) (init : TM.Config A Q I)
    (steps cells : ℕ) : Prop :=
  ∃ visited : Finset (I × ℤ), visited.card ≤ cells ∧
    ∀ u : ℕ, u ≤ steps → ∀ c : TM.Config A Q I,
      Trace (TM.advance m) init u c → ∀ i : I, (i, (c.tape i).pos) ∈ visited

def haltingTimes {A Q I : Type} (m : TM.Rule A Q I)
    (load : List Bool → List Bool → TM.Config A Q I) (n : ℕ) : Set ℕ :=
  {t | ∃ x y, x.length = n ∧ y.length = n ∧ ∃ c,
    Trace (TM.advance m) (load x y) t c ∧ TM.advance m c = none}

/-- The maximum is over the actual halting times for all input pairs of length
`n`. A single excess exponent tends to zero for the same machine. -/
def UniformWorstCaseSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (W n : ℝ) ≤ n*(1+Real.log n)^((1 : ℝ) / (2 : ℕ) + δ n)) ∧
    (∀ n : ℕ, 0 < n → IsGreatest
      (haltingTimes m (initialConfig start inp bit sep blank) n) (W n)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2*n ∧
        bitValue z = bitValue x*bitValue y ∧ VisitsAtMost m init t (S*n)

end NearSquareRoot

namespace NearSquareRoot

open IntegerMultiplication

noncomputable def logScale (n : ℕ) : ℝ := 1 + Real.log n

end NearSquareRoot

namespace MultitapeWeakETH

open IntegerMultiplication

abbrev Word (n : ℕ) := Fin n → Bool

/-- Words on the physical input and output tapes are most significant bit first. -/
def lowProduct {n : ℕ} (x y : Word n) : Word n := fun index =>
  (bitValue (List.ofFn x) * bitValue (List.ofFn y)).testBit (n - 1 - index.val)

def errors {n : ℕ} (x y : Word n) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

/-- Input-independent initial contents, control and head positions, with two
prescribed nonoverlapping intervals of input cells. -/
structure InputLayout (A Q I : Type) where
  background : ℕ → TM.Config A Q I
  leftTape : I
  rightTape : I
  leftStart : ℕ → ℤ
  rightStart : ℕ → ℤ
  disjointInputs : ∀ n (i j : Fin n),
    leftTape ≠ rightTape ∨ leftStart n + i.val ≠ rightStart n + j.val

noncomputable def InputLayout.load {A Q I : Type} (layout : InputLayout A Q I)
    (bit : Bool → A) {n : ℕ} (x y : Word n) : TM.Config A Q I := by
  classical
  let base := layout.background n
  exact ⟨base.pc, fun tape => ⟨(base.tape tape).pos, fun offset =>
    let cell := (base.tape tape).pos + offset
    let ix := cell - layout.leftStart n
    let iy := cell - layout.rightStart n
    if hx : tape = layout.leftTape ∧ 0 ≤ ix ∧ ix.toNat < n then bit (x ⟨ix.toNat, hx.2.2⟩)
    else if hy : tape = layout.rightTape ∧ 0 ≤ iy ∧ iy.toNat < n then bit (y ⟨iy.toNat, hy.2.2⟩)
    else (base.tape tape).view offset⟩⟩

/-- Each choice selects a local transition on the symbols under the heads. The
output interval can depend on length, for example the suffix of a full product. -/
structure Machine where
  Alphabet : Type
  State : Type
  Tapes : Type
  Choice : Type
  [alphabetFinite : Finite Alphabet]
  [stateFinite : Finite State]
  [tapesFinite : Finite Tapes]
  [choiceFintype : Fintype Choice]
  [choiceNonempty : Nonempty Choice]
  bit : Bool → Alphabet
  bit_injective : Function.Injective bit
  sep : Alphabet
  blank : Alphabet
  markers : ∀ b, bit b ≠ sep ∧ bit b ≠ blank
  sep_ne_blank : sep ≠ blank
  input : Tapes
  output : Tapes
  offset : ℕ → ℤ
  start : State
  rule : Choice → TM.Rule Alphabet State Tapes
  accepts : State → Bool
  layout : Option (InputLayout Alphabet State Tapes) := none

attribute [instance] Machine.choiceFintype Machine.choiceNonempty

abbrev Config (M : Machine) := TM.Config M.Alphabet M.State M.Tapes

noncomputable def initial (M : Machine) {n : ℕ} (x y : Word n) : Config M :=
  match M.layout with
  | none =>
    NearSquareRoot.initialConfig M.start M.input M.bit M.sep M.blank (List.ofFn x) (List.ofFn y)
  | some layout => layout.load M.bit x y

/-- Execute a prefix of choices. A further transition from an already halted run fails. -/
def run (M : Machine) (coins : ℕ → M.Choice) (init : Config M) : ℕ → Option (Config M)
  | 0 => some init
  | t + 1 => (run M coins init t).bind (TM.advance (M.rule (coins t)))

def writes (M : Machine) {n : ℕ} (cfg : Config M) (out : Word n) : Prop :=
  ∀ i, (cfg.tape M.output).absolute (M.offset n + i.val) = M.bit (out i)

def timely (M : Machine) {n : ℕ} (T : ℕ) (seed : Fin (T + 1) → M.Choice)
    (x y out : Word n) : Prop := ∃ t, ∃ ht : t ≤ T, ∃ cfg,
  run M (fun j => seed ⟨min j T, Nat.lt_succ_of_le (min_le_right ..)⟩) (initial M x y) t =
    some cfg ∧ TM.advance (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩)) cfg = none ∧
    M.accepts cfg.pc = true ∧ writes M cfg out

noncomputable def density {n : ℕ} (event : Word n → Word n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun xy : Word n × Word n => event xy.1 xy.2).card : ℝ) /
    Fintype.card (Word n × Word n)

noncomputable def accurateDensity (M : Machine) (n T : ℕ) (seed : Fin (T + 1) → M.Choice) :=
  density fun x y : Word n => ∃ out, timely M T seed x y out ∧
    100 * errors out (lowProduct x y) ≤ n

/-- A distribution on private transition schedules, sampled independently of
the input pair. At each time the selected rule still sees only the local view. -/
structure CoinLaw (M : Machine) (T : ℕ) where
  mass : (Fin (T + 1) → M.Choice) → ℝ
  nonneg : ∀ seed, 0 ≤ mass seed
  total : ∑ seed, mass seed = 1

noncomputable def success (M : Machine) (n T : ℕ) (law : CoinLaw M T) : ℝ :=
  ∑ seed, law.mass seed * accurateDensity M n T seed

def Sound (M : Machine) : Prop := ∀ n T seed (x y out : Word n),
  timely M T seed x y out → out = lowProduct x y

noncomputable def nondetDensity (M : Machine) (n T : ℕ) : ℝ :=
  density fun x y : Word n => ∃ seed out, timely M T seed x y out

noncomputable def threshold (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 100)

noncomputable def scale (n : ℕ) : ℝ := n * Real.sqrt (Real.logb 2 n)

def LowerBound (event : ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T, event n T → c * scale n ≤ T

def MainStatement : Prop := ∀ M : Machine,
  LowerBound (fun n T => ∃ law, threshold n ≤ success M n T law) ∧
  (Sound M → LowerBound (fun n T => threshold n ≤ nondetDensity M n T))

open NearSquareRoot Filter

/-- One fixed deterministic rule writes the full product within the clock at every positive width. -/
def ExactClock (W : ℕ → ℕ) : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q) (rule : TM.Rule A Q I),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, ∃ t ≤ W n, ∃ cfg z,
      Trace (TM.advance rule) (initialConfig start inp bit sep blank (List.ofFn x) (List.ofFn y))
        t cfg ∧ TM.advance rule cfg = none ∧ TM.whole blank (z.map bit) (cfg.tape out) ∧
      z.length = 2 * n ∧ bitValue z = bitValue (List.ofFn x) * bitValue (List.ofFn y)

def Achievable (r : ℝ) : Prop := ∃ W : ℕ → ℕ, ExactClock W ∧ ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n in atTop, (W n : ℝ) ≤ C * n * logScale n ^ r

end MultitapeWeakETH
end OAI.Computability


