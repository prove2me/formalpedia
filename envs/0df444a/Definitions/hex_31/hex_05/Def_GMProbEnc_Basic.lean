-- Prove2me | Definitions.hex_31.hex_05.Def_GMProbEnc_Basic
-- name    : GMProbEnc_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:46.411775+00:00
-- url     : https://prove2.me/theorems/31056d76-46ee-5461-bcdf-6be82ce23c36
-- title:
--   Polynomials, Boolean circuits, ε-approximation, Las Vegas samplers and oracle algorithms
-- statement:
--   Shared objects of the mission.
--
--   - **Polynomials.** $P\in\mathbb N[X]$ with $P(k)\ge 1$ for every $k$ (`PosPoly`), so that $1/P(k)$ (`recip P k`) is a positive real. "For all sufficiently large $k\in N'$" is `EventuallyIn N'`. A quantity $c_k$ *grows faster than any polynomial in $k$* when for every polynomial $R$, eventually $c_k>R(k)$; the statements write "every circuit with the property has more than $R(k)$ gates", so a minimum over an empty set counts as $+\infty$.
--   - **Boolean circuits.** Gates AND, OR (fan-in two) and NOT in topological order; a circuit with $n$ inputs and $m$ outputs; its **size** is its number of gates. A circuit reads a bit string through its $n$ input wires (missing bits are $0$). `Circuit.code` is a self-delimiting description of a circuit.
--   - **$\varepsilon$-approximation** (p. 277): $C[\cdot]$ $\varepsilon$-approximates $B:\Omega\to\{0,1\}$ if $C[x]=B[x]$ for at least a fraction $\tfrac12+\varepsilon$ of the $x\in\Omega$, written $\#\{x\in\Omega: C[x]=B[x]\}\ge(\tfrac12+\varepsilon)|\Omega|$. "For (at least) a fraction $\delta$ of $T$" is $\#\{t\in T:p(t)\}\ge\delta|T|$.
--   - **Probabilities** of probability mass functions; the output law of a published probabilistic algorithm with explicit coins (`CoinAlg`).
--   - **Las Vegas algorithms.** A probabilistic polynomial-time trial whose output `true :: y` is a success with result $y$; the algorithm repeats the trial with fresh coins until success, so its output law is the trial's law conditioned on success. It runs in **expected polynomial time** when the trial is probabilistic polynomial time and succeeds with probability at least $1/q(|\text{input}|)$ for a polynomial $q$. The paper's exact samplers are of this form (p. 279, "Else go to Step 1"; p. 296).
--   - **Probabilistic oracle algorithms** (Theorem 1): a polynomial-time map from the transcript (input, coins, oracle answers so far) to the next action — halt with an output, or query the oracle $O[q,n]$; at most polynomially many coins and oracle calls.
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), pp. 277, 279–280, 293 (ε-approximation; probabilistic machines)

import Mathlib
import Definitions.hex_9a.hex_1c.Def_PPADSIS_SubexpSIS_Algorithms
import Definitions.hex_39.hex_3b.Def_PPADSIS_SubexpSIS_Encoding

set_option autoImplicit false

open Polynomial

noncomputable section

namespace GMProbEnc

/-! # Basic objects (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Sections 3–6)

Polynomials and the phrase "grows faster than any polynomial", Boolean circuits and their size,
ε-approximation (p. 277), probabilities of finite laws, Las Vegas (expected polynomial time)
samplers built on the published probabilistic polynomial-time algorithms with explicit coins,
and probabilistic oracle algorithms (Theorem 1, p. 293). -/

open PPADSIS.SubexpSIS

/-! ## Polynomials -/

/-- A polynomial `P ∈ ℕ[X]` with `P(k) ≥ 1` for every `k`, so that `1/P(k)` is a positive real
(the paper's `1/P(k)`, "a fraction 1/P(k)"). -/
def PosPoly (P : ℕ[X]) : Prop := ∀ k : ℕ, 0 < P.eval k

/-- The real number `1/P(k)`. -/
def recip (P : ℕ[X]) (k : ℕ) : ℝ := 1 / ((P.eval k : ℕ) : ℝ)

/-- "For all sufficiently large `k` in `N'`": some threshold `K` such that `p k` holds for every
`k ∈ N'` with `k ≥ K`. A quantity `c_k` (a minimum circuit size) **grows faster than any
polynomial in `k`** when, for every polynomial `R`, `EventuallyIn N' (fun k => R(k) < c_k)`; the
statements of the mission write this as "every circuit with the property has more than `R(k)`
gates", so that a minimum over an empty set of circuits counts as `+∞`. -/
def EventuallyIn (N' : Set ℕ) (p : ℕ → Prop) : Prop :=
  ∃ K : ℕ, ∀ k ∈ N', K ≤ k → p k

/-! ## Boolean circuits -/

/-- A gate of a Boolean circuit over the basis {AND, OR, NOT} (fan-in two for AND and OR). Its
arguments are wire indices: wires `0, …, n-1` are the inputs, wire `n + j` is the output of gate
`j`. -/
inductive Gate : Type
  | and (a b : ℕ)
  | or (a b : ℕ)
  | not (a : ℕ)

/-- The wires a gate reads. -/
def Gate.args : Gate → List ℕ
  | .and a b => [a, b]
  | .or a b => [a, b]
  | .not a => [a]

/-- The value of a gate, given the values of the wires computed so far (a list indexed by wire). -/
def Gate.eval (vals : List Bool) : Gate → Bool
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false
  | .not a => !(vals.getD a false)

/-- A Boolean circuit with `n` inputs and `m` outputs: a list of gates in topological order (gate
`j` reads only inputs and gates `< j`) and, for each output, the wire it reads. -/
structure Circuit (n m : ℕ) where
  gates : List Gate
  out : Fin m → ℕ
  wf_gates : ∀ (j : ℕ) (h : j < gates.length), ∀ a ∈ (gates.get ⟨j, h⟩).args, a < n + j
  wf_out : ∀ o : Fin m, out o < n + gates.length

/-- The **size** of a circuit: its number of gates. -/
def Circuit.size {n m : ℕ} (C : Circuit n m) : ℕ := C.gates.length

/-- The values of all wires (inputs first, then the gates in order) on input `x`. -/
def wireValues {n : ℕ} (x : Fin n → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval vals]) (List.ofFn x)

/-- The output of a circuit on input `x`. -/
def Circuit.eval {n m : ℕ} (C : Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun o => (wireValues x C.gates).getD (C.out o) false

/-- Feeding a bit string to `n` input wires: wire `j` receives bit `j` of `s`, and `false` when `s`
is shorter than `n`. -/
def wires (n : ℕ) (s : List Bool) : Fin n → Bool := fun j => s.getD j false

/-- The output string of a circuit on the input string `s`. -/
def Circuit.evalStr {n m : ℕ} (C : Circuit n m) (s : List Bool) : List Bool :=
  List.ofFn (C.eval (wires n s))

/-- The output bit of a one-output circuit on the input string `s`. -/
def Circuit.bit {n : ℕ} (C : Circuit n 1) (s : List Bool) : Bool :=
  C.eval (wires n s) 0

/-- A circuit with any number of inputs and outputs. -/
abbrev AnyCircuit : Type := Σ n m : ℕ, Circuit n m

/-- The size of a circuit with any number of inputs and outputs. -/
def AnyCircuit.size (C : AnyCircuit) : ℕ := C.2.2.size

/-- A self-delimiting description of a circuit as a bit string: the numbers of inputs and outputs,
the gates (a tag and the argument wires) and the output wires, each number in the published
self-delimiting code `encNat`. -/
def Circuit.code {n m : ℕ} (C : Circuit n m) : List Bool :=
  encNat n ++ encNat m ++ encNat C.gates.length ++
    C.gates.flatMap (fun g => match g with
      | .and a b => encNat 0 ++ encNat a ++ encNat b
      | .or a b => encNat 1 ++ encNat a ++ encNat b
      | .not a => encNat 2 ++ encNat a) ++
    (List.ofFn C.out).flatMap encNat

/-! ## ε-approximation and fractions (p. 277, p. 293) -/

open Classical in
/-- **ε-approximation** (p. 277): `g` agrees with the predicate `B` on at least a fraction
`1/2 + ε` of the finite set `Ω`, written without division as
`#{x ∈ Ω : g x = B x} ≥ (1/2 + ε)·|Ω|`. -/
def Approximates {α : Type} (Ω : Finset α) (B : α → Bool) (g : α → Bool) (ε : ℝ) : Prop :=
  (((Ω.filter fun x => g x = B x).card : ℕ) : ℝ) ≥ (1 / 2 + ε) * (Ω.card : ℝ)

open Classical in
/-- "`p` holds for (at least) a fraction `δ` of the elements of `T`":
`#{t ∈ T : p t} ≥ δ·|T|`. -/
def AtLeastFraction {α : Type} (T : Finset α) (p : α → Prop) (δ : ℝ) : Prop :=
  (((T.filter p).card : ℕ) : ℝ) ≥ δ * (T.card : ℝ)

/-! ## Probabilities -/

/-- `Pr_{a ∼ μ}[E a]` for a probability mass function `μ`. -/
def prob {α : Type} (μ : PMF α) (E : α → Prop) : ℝ :=
  (μ.toOuterMeasure {a | E a}).toReal

/-- The uniform law on `{0,1}^c`, as coin strings. -/
def coinLaw (c : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin c → Bool)).map List.ofFn

/-- The output law of a published probabilistic algorithm with explicit coins (`CoinAlg`) on
input `a`: its output on `numCoins a` uniform coins. -/
def coinAlgLaw {ι : Type} {code : ι → List Bool} (A : CoinAlg code) (a : ι) : PMF (List Bool) :=
  (coinLaw (A.numCoins a)).map (A.run a)

/-! ## Las Vegas samplers (expected polynomial time) -/

/-- A trial output `true :: y` is a success with result `y`; any other output is a failure. -/
def TrialSuccess (o : List Bool) : Prop := o.head? = some true

/-- A **Las Vegas algorithm** on inputs `a : ι` written as `code a`: a probabilistic algorithm with
explicit coins (the *trial*) that is repeated with fresh coins until it succeeds. Its output is the
result of the first successful trial. The paper's exact samplers have this form (p. 279, Steps
1–2, "Else go to Step 1"; p. 296, algorithm `A₁`, "repeat … until"). -/
structure LVAlg {ι : Type} (code : ι → List Bool) where
  trial : CoinAlg code

open Classical in
/-- The output law of a Las Vegas algorithm on input `a`: the law of a trial's result conditioned
on success. (When the trial never succeeds the algorithm does not halt; this junk value `[]` is
excluded by `IsExpPoly`.) -/
def LVAlg.law {ι : Type} {code : ι → List Bool} (A : LVAlg code) (a : ι) : PMF (List Bool) :=
  if h : ∃ o ∈ {o : List Bool | TrialSuccess o}, o ∈ (coinAlgLaw A.trial a).support then
    ((coinAlgLaw A.trial a).filter {o | TrialSuccess o} h).map List.tail
  else PMF.pure []

/-- The Las Vegas algorithm runs in **expected polynomial time**: its trial is a published
probabilistic polynomial-time algorithm (`CoinAlg.IsPPT`), and on every input `a` a trial succeeds
with probability at least `1/q(|code a|)` for a polynomial `q`, so the expected number of trials
is at most `q(|code a|)`. Every probabilistic polynomial-time algorithm is such an algorithm (its
trial always succeeds). -/
def LVAlg.IsExpPoly {ι : Type} {code : ι → List Bool} (A : LVAlg code) : Prop :=
  A.trial.IsPPT ∧ ∃ q : ℕ[X], ∀ a : ι,
    1 ≤ ((q.eval (code a).length : ℕ) : ℝ) * prob (coinAlgLaw A.trial a) TrialSuccess

/-! ## Probabilistic oracle algorithms (Theorem 1, p. 293) -/

/-- Decoding of the published self-delimiting string code `encStr`: reads pairs `1b` until a `0`,
returns the decoded string and the rest. -/
def decStr : List Bool → List Bool × List Bool
  | true :: b :: rest => let r := decStr rest; (b :: r.1, r.2)
  | _ :: rest => ([], rest)
  | [] => ([], [])

/-- A **probabilistic oracle algorithm** for an oracle `O : ℕ × ℕ → {0,1}` (written `O[q, n]`): it
reads `coins(|w|)` uniform coins on input `w` and makes at most `calls(|w|)` oracle calls. A
deterministic map `next` sends the transcript (the input, then the coins, then the oracle's answers
so far) to the next action: `true :: y` halts with output `y`, `false :: encStr q ++ encStr n`
calls the oracle on `(valBE q, valBE n)`, whose answer bit is appended to the transcript. -/
structure OracleAlg where
  coins : ℕ[X]
  calls : ℕ[X]
  next : List Bool → List Bool

/-- The run of an oracle algorithm from transcript `t` with `r` remaining oracle calls; when the
budget is exhausted the action is read as the output. -/
def OracleAlg.runFrom (A : OracleAlg) (O : ℕ → ℕ → Bool) : ℕ → List Bool → List Bool
  | 0, t => (A.next t).tail
  | r + 1, t =>
    let a := A.next t
    if a.head? = some false then
      let q := decStr a.tail
      let n := decStr q.2
      A.runFrom O r (t ++ [O (valBE q.1) (valBE n.1)])
    else a.tail

/-- The output of the oracle algorithm on input `w` with coin string `c`. -/
def OracleAlg.run (A : OracleAlg) (O : ℕ → ℕ → Bool) (w c : List Bool) : List Bool :=
  A.runFrom O (A.calls.eval w.length) (w ++ c)

/-- `Pr[E(A^O(w))]` over the `coins(|w|)` uniform coins of the algorithm. -/
def OracleAlg.prob (A : OracleAlg) (O : ℕ → ℕ → Bool) (w : List Bool) (E : List Bool → Prop) :
    ℝ :=
  GMProbEnc.prob (coinLaw (A.coins.eval w.length)) (fun c => E (A.run O w c))

/-- The oracle algorithm runs in **polynomial time** (counting one step per oracle call): its
next-action map is polynomial-time computable (the published `PolyTimeComputable`, multi-stack
Turing machines). Since the transcript has length at most `|w| + coins(|w|) + calls(|w|)` and there
are at most `calls(|w|) + 1` actions, the total time is polynomial in `|w|`. -/
def OracleAlg.IsPoly (A : OracleAlg) : Prop := QAlgorithms.Complexity.PolyTimeComputable A.next

end GMProbEnc


