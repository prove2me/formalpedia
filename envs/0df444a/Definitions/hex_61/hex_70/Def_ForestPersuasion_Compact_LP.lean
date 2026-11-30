-- Prove2me | Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
-- name    : ForestPersuasion_Compact_LP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:15:31.190607+00:00
-- url     : https://prove2.me/theorems/61708c0b-a8d4-5f3a-be26-97982a83bb0c
-- title:
--   Compact LP for symmetric forest persuasion
-- statement:
--   A polynomial-size linear program whose optimum is the sender's optimal value $V^*$ for a symmetric sender utility $u(S)=f(|S|)$ on a forest hierarchy with $n$ receivers.
--
--   **Nodes and states.** The nodes are the receivers $0,\dots,n-1$ together with a dummy root $r=n$, which is the parent of every receiver that has no parent. The *grid* has $n+2$ indices: index $0$ is the value $\tau_0=0$, index $1$ is $\tau_1=1$, and index $i+2$ is the persuasion threshold $\tau_{i+2}=t_i=\dfrac{b_i}{a_i+b_i}$ of receiver $i$, where $a_i=v_i(1,1)-v_i(1,0)$ and $b_i=v_i(0,0)-v_i(0,1)$. A *state* is a pair $(g,\kappa)$ of a grid index and a count $\kappa\in\{0,\dots,n\}$. For a receiver $\xi$ in state $b=(g,\kappa)$ write
--   $$\beta_\xi(b)=\kappa+\mathbb 1[\tau_g\ge t_\xi]$$
--   for the number of adopters it contributes to its parent's subtree.
--
--   **Variables** (all nonnegative):
--   1. $\mathrm{val}$, the objective;
--   2. $W_{j,\xi}(a,c)$ for nodes $j$, $\xi\in\{0,\dots,n\}$, states $a$, counts $c$: the probability that node $j$ is in state $a$ and its children with index $<\xi$ contribute $c$ adopters;
--   3. $Y_{j,\xi}(a,c,b)$ for receivers $\xi$: the probability that, in addition, child $\xi$ of $j$ is in state $b$.
--
--   **Constraints** (equalities, listed in readable form in `CFeas`): the partial count starts at $0$ and ends at the count of the state; along children it is updated by $\beta_\xi$ and is unchanged at non-children; the law of a receiver's state is its marginal in the parent's chain; the martingale condition
--   $$\sum_{a,c}(\tau_{a_1}-\tau_{b_1})\,Y_{p(\xi),\xi}(a,c,b)=0;$$
--   the dummy root's grid value is the state of nature, with probabilities $\mu$ and $1-\mu$; and
--   $$\mathrm{val}=\sum_a f(\kappa(a))\,W_{r,0}(a,0).$$
--
--   In the integer form `coefZ`/`rhsZ`, threshold differences are multiplied by $L=\prod_i \mathrm{den}(t_i)$, the prior rows by the denominator of $\mu$, and the objective row by $\prod_k\mathrm{den} f(k)$, so all data are integers. `lpWord` is the program $\max\{x_{\mathrm{val}}: Ax\le b,\ x\ge0\}$ (each equality as two opposite rows), encoded as number of rows, number of variables, the row-major matrix, the right-hand sides and the objective, each integer as sign, magnitude, and denominator $1$.
--
--   This program is a compact reformulation of the relaxation LP (2) of §5 of the source: the paper's joint law over all grid vectors is replaced by a Markov chain over each node's children, so that both the number of variables and the number of constraints are polynomial in $n$.
--
--   **Formalization Note.** Variables are `Unit ⊕ (WIdx n ⊕ YIdx n)`; constraints are the inductive `Eqn n`. The enumerations `varList`, `eqnList`, `rowList` fix the order used in `lpWord`.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, §5 (proof of Theorem 9, LP (2), pp. 11-14); compact chain reformulation

import Mathlib
import Definitions.hex_c7.hex_03.Def_ForestPersuasion_Symmetric_Encoding

open scoped NNReal ENNReal

namespace ForestPersuasion.Compact

open ForestPersuasion.Symmetric

/-! # A polynomial-size linear program for the symmetric forest persuasion problem

Nodes `Fin (n+1)`: the receivers `0,…,n-1` and a dummy root `n = Fin.last n`, the parent of every
receiver without a parent.  A *state* is a pair `(g, κ)` of a grid index `g : Fin (n+2)` and a
count `κ : Fin (n+1)`; grid index `0` is the value `0`, index `1` is the value `1`, and index
`i+2` is the threshold of receiver `i`.  The variables are
* `val` (the objective),
* `W j ξ a c`: probability that node `j` is in state `a` and its children with index `< ξ`
  contribute `c` adopters,
* `Y j ξ a c b`: probability that node `j` is in state `a`, its children with index `< ξ`
  contribute `c` adopters, and receiver `ξ` (a child of `j`) is in state `b`.
All coefficients are integers. -/

/-- States: grid index and descendant adopter count. -/
abbrev St (n : ℕ) := Fin (n + 2) × Fin (n + 1)

/-- Index of a `W` variable `(j, ξ, a, c)`. -/
abbrev WIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1) × St n × Fin (n + 1)

/-- Index of a `Y` variable `(j, ξ, a, c, b)`. -/
abbrev YIdx (n : ℕ) := Fin (n + 1) × Fin n × St n × Fin (n + 1) × St n

/-- LP variables: the value, the `W` variables and the `Y` variables. -/
abbrev Var (n : ℕ) := Unit ⊕ (WIdx n ⊕ YIdx n)

/-- The objective variable. -/
abbrev vVal {n : ℕ} : Var n := Sum.inl ()

/-- The variable `W j ξ a c`. -/
abbrev vW {n : ℕ} (j ξ : Fin (n + 1)) (a : St n) (c : Fin (n + 1)) : Var n :=
  Sum.inr (Sum.inl (j, ξ, a, c))

/-- The variable `Y j ξ a c b`. -/
abbrev vY {n : ℕ} (j : Fin (n + 1)) (ξ : Fin n) (a : St n) (c : Fin (n + 1)) (b : St n) :
    Var n :=
  Sum.inr (Sum.inr (j, ξ, a, c, b))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Labels of the equality constraints. -/
inductive Eqn (n : ℕ) where
  | start (j : Fin (n + 1)) (a : St n) (c : Fin (n + 1))
  | finish (j : Fin (n + 1)) (a : St n) (c : Fin (n + 1))
  | out (j : Fin (n + 1)) (ξ : Fin n) (a : St n) (c : Fin (n + 1))
  | inn (j : Fin (n + 1)) (ξ : Fin n) (a : St n) (c : Fin (n + 1))
  | ovf (j : Fin (n + 1)) (ξ : Fin n) (a : St n) (c : Fin (n + 1)) (b : St n)
  | law (ξ : Fin n) (b : St n)
  | mart (ξ : Fin n) (b : St n)
  | rootGrid (a : St n)
  | prior (w : Bool)
  | obj
  deriving DecidableEq, Fintype

/-! ## Numerical data -/

/-- The threshold `b/(a+b)` of receiver `i`, with `a = v_i(1,1)-v_i(1,0)`, `b = v_i(0,0)-v_i(0,1)`. -/
def thr (R : RawInstance) (i : Fin R.n) : ℚ :=
  (R.receiverUtility i false false - R.receiverUtility i false true) /
    ((R.receiverUtility i true true - R.receiverUtility i true false) +
      (R.receiverUtility i false false - R.receiverUtility i false true))

/-- Integer numerator `Bn·Ad` of the threshold, from reduced payoff fractions. -/
def tnum (R : RawInstance) (i : Fin R.n) : ℤ :=
  let u := R.receiverUtility i
  let ad : ℤ := (u true true).den * (u true false).den
  let bn : ℤ := (u false false).num * (u false true).den - (u false true).num * (u false false).den
  bn * ad

/-- Integer denominator `An·Bd + Bn·Ad` of the threshold. -/
def tden (R : RawInstance) (i : Fin R.n) : ℤ :=
  let u := R.receiverUtility i
  let an : ℤ := (u true true).num * (u true false).den - (u true false).num * (u true true).den
  let ad : ℤ := (u true true).den * (u true false).den
  let bn : ℤ := (u false false).num * (u false true).den - (u false true).num * (u false false).den
  let bd : ℤ := (u false false).den * (u false true).den
  an * bd + bn * ad

/-- Common denominator `L = ∏ᵢ tden i` of all thresholds. -/
def bigL (R : RawInstance) : ℤ :=
  ((List.finRange R.n).map (tden R)).prod

/-- `L·τ(g)` as an integer: `0`, `L`, or `tnum i · ∏_{i' ≠ i} tden i'`. -/
def tauN (R : RawInstance) (g : Fin (R.n + 2)) : ℤ :=
  if h : g.val < 2 then (if g.val = 0 then 0 else bigL R)
  else
    tnum R ⟨g.val - 2, by omega⟩ *
      (((List.finRange R.n).filter (fun i' => i' ≠ ⟨g.val - 2, by omega⟩)).map (tden R)).prod

/-- The real grid value `τ(g)`. -/
noncomputable def tau (R : RawInstance) (g : Fin (R.n + 2)) : ℝ :=
  if h : g.val < 2 then (if g.val = 0 then 0 else 1) else (thr R ⟨g.val - 2, by omega⟩ : ℝ)

/-- Grid index of the threshold of receiver `i`. -/
def thrIdx {n : ℕ} (i : Fin n) : Fin (n + 2) := ⟨i.val + 2, by omega⟩

/-- Integer form of "receiver `ξ` adopts at grid value `τ(g)`" (used in the LP data). -/
def adoptZ (R : RawInstance) (ξ : Fin R.n) (g : Fin (R.n + 2)) : Bool :=
  decide (tauN R (thrIdx ξ) ≤ tauN R g)

/-- Contribution `κ + 1[adopts]` of a child `ξ` in state `b` (integer-data form). -/
def betaZ (R : RawInstance) (ξ : Fin R.n) (b : St R.n) : ℕ :=
  b.2.val + if adoptZ R ξ b.1 then 1 else 0

/-- Contribution `κ + 1[τ(g) ≥ t_ξ]` of a child `ξ` in state `b` (real form). -/
noncomputable def beta (R : RawInstance) (ξ : Fin R.n) (b : St R.n) : ℕ :=
  b.2.val + if (thr R ξ : ℝ) ≤ tau R b.1 then 1 else 0

/-- The node that is the parent of receiver `ξ` (the dummy root `Fin.last` for roots). -/
def parentNode (R : RawInstance) (ξ : Fin R.n) : Fin (R.n + 1) :=
  match R.parent ξ with
  | none => Fin.last R.n
  | some p => p.castSucc

/-- `F = ∏ₖ den f(k)`. -/
def bigF (R : RawInstance) : ℤ :=
  ((List.finRange (R.n + 1)).map (fun k => ((R.senderUtility k).den : ℤ))).prod

/-- `F·f(κ)` as an integer. -/
def fN (R : RawInstance) (κ : Fin (R.n + 1)) : ℤ :=
  (R.senderUtility κ).num *
    (((List.finRange (R.n + 1)).filter (fun k => k ≠ κ)).map
      (fun k => ((R.senderUtility k).den : ℤ))).prod

/-- Indicator as an integer. -/
def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-! ## The integer constraint matrix -/

/-- Coefficient of variable `v` in equation `e` (all equations have the form `∑ coef·x = rhs`). -/
def coefZ (R : RawInstance) : Eqn R.n → Var R.n → ℤ
  | .start j a c, .inr (.inl (j', ξ, a', c')) =>
      ind (j' = j ∧ ξ = 0 ∧ a' = a ∧ c' = c ∧ c ≠ 0)
  | .finish j a c, .inr (.inl (j', ξ, a', c')) =>
      ind (j' = j ∧ ξ = Fin.last R.n ∧ a' = a ∧ c' = c) -
        ind (j' = j ∧ ξ = 0 ∧ a' = a ∧ c' = 0 ∧ c = a.2)
  | .out j ξ a c, .inr (.inl (j', ζ, a', c')) =>
      if parentNode R ξ = j then -ind (j' = j ∧ ζ = ξ.castSucc ∧ a' = a ∧ c' = c)
      else ind (j' = j ∧ ζ = ξ.succ ∧ a' = a ∧ c' = c) -
        ind (j' = j ∧ ζ = ξ.castSucc ∧ a' = a ∧ c' = c)
  | .out j ξ a c, .inr (.inr (j', ζ, a', c', _)) =>
      if parentNode R ξ = j then ind (j' = j ∧ ζ = ξ ∧ a' = a ∧ c' = c) else 0
  | .inn j ξ a c, .inr (.inl (j', ζ, a', c')) =>
      if parentNode R ξ = j then ind (j' = j ∧ ζ = ξ.succ ∧ a' = a ∧ c' = c) else 0
  | .inn j ξ a c, .inr (.inr (j', ζ, a', c', b')) =>
      if parentNode R ξ = j then
        -ind (j' = j ∧ ζ = ξ ∧ a' = a ∧ c'.val + betaZ R ξ b' = c.val)
      else 0
  | .ovf j ξ a c b, .inr (.inr (j', ζ, a', c', b')) =>
      ind (parentNode R ξ = j ∧ R.n < c.val + betaZ R ξ b ∧
        j' = j ∧ ζ = ξ ∧ a' = a ∧ c' = c ∧ b' = b)
  | .law ξ b, .inr (.inl (j, ζ, a, c)) =>
      ind (j = ξ.castSucc ∧ ζ = 0 ∧ a = b ∧ c = 0)
  | .law ξ b, .inr (.inr (j, ζ, _, _, b')) =>
      -ind (j = parentNode R ξ ∧ ζ = ξ ∧ b' = b)
  | .mart ξ b, .inr (.inr (j, ζ, a, _, b')) =>
      ind (j = parentNode R ξ ∧ ζ = ξ ∧ b' = b) * (tauN R a.1 - tauN R b.1)
  | .rootGrid a, .inr (.inl (j, ξ, a', c)) =>
      ind (j = Fin.last R.n ∧ ξ = 0 ∧ a' = a ∧ c = 0 ∧ 2 ≤ a.1.val)
  | .prior w, .inr (.inl (j, ξ, a, c)) =>
      ind (j = Fin.last R.n ∧ ξ = 0 ∧ c = 0 ∧ a.1.val = (if w then 1 else 0)) *
        (R.prior.den : ℤ)
  | .obj, .inl _ => bigF R
  | .obj, .inr (.inl (j, ξ, a, c)) =>
      -(ind (j = Fin.last R.n ∧ ξ = 0 ∧ c = 0) * fN R a.2)
  | _, _ => 0

/-- Right-hand side of equation `e`. -/
def rhsZ (R : RawInstance) : Eqn R.n → ℤ
  | .prior true => R.prior.num
  | .prior false => (R.prior.den : ℤ) - R.prior.num
  | _ => 0

/-- Feasibility of a real point for the integer LP: nonnegativity and all equations. -/
def Feasible (R : RawInstance) (x : Var R.n → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ e : Eqn R.n, ∑ v, (coefZ R e v : ℝ) * x v = (rhsZ R e : ℝ)

/-! ## Readable form of feasibility (used by the probabilistic arguments) -/

/-- Readable feasibility, for valid instances equivalent to `Feasible`. -/
def CFeas (R : RawInstance) (val : ℝ)
    (W : Fin (R.n + 1) → Fin (R.n + 1) → St R.n → Fin (R.n + 1) → ℝ)
    (Y : Fin (R.n + 1) → Fin R.n → St R.n → Fin (R.n + 1) → St R.n → ℝ) : Prop :=
  0 ≤ val ∧ (∀ j ξ a c, 0 ≤ W j ξ a c) ∧ (∀ j ξ a c b, 0 ≤ Y j ξ a c b) ∧
  -- start: no contribution before the first child
  (∀ j a c, c ≠ 0 → W j 0 a c = 0) ∧
  -- finish: the children contribute exactly the count of the state
  (∀ j a c, W j (Fin.last R.n) a c = if c = a.2 then W j 0 a 0 else 0) ∧
  -- out: for a child, the joint law with the child's state has the right marginal
  (∀ j ξ a c, parentNode R ξ = j → ∑ b, Y j ξ a c b = W j ξ.castSucc a c) ∧
  -- skip: a non-child does not change the partial count
  (∀ j ξ a c, parentNode R ξ ≠ j → W j ξ.succ a c = W j ξ.castSucc a c) ∧
  -- inn: transition of the partial count through a child
  (∀ j ξ a c', parentNode R ξ = j →
    W j ξ.succ a c' = ∑ c, ∑ b, if c.val + beta R ξ b = c'.val then Y j ξ a c b else 0) ∧
  -- ovf: no overflow of the partial count
  (∀ j ξ a c b, parentNode R ξ = j → R.n < c.val + beta R ξ b → Y j ξ a c b = 0) ∧
  -- law: the law of a receiver's state is the marginal in its parent's chain
  (∀ ξ b, W ξ.castSucc 0 b 0 = ∑ a, ∑ c, Y (parentNode R ξ) ξ a c b) ∧
  -- mart: the parent's posterior has conditional mean the child's posterior
  (∀ ξ b, ∑ a, ∑ c, (tau R a.1 - tau R b.1) * Y (parentNode R ξ) ξ a c b = 0) ∧
  -- the dummy root's grid value is the state `ω ∈ {0,1}`
  (∀ a : St R.n, 2 ≤ a.1.val → W (Fin.last R.n) 0 a 0 = 0) ∧
  (∑ κ, W (Fin.last R.n) 0 (1, κ) 0 = (R.prior : ℝ)) ∧
  (∑ κ, W (Fin.last R.n) 0 (0, κ) 0 = 1 - (R.prior : ℝ)) ∧
  -- objective
  val = ∑ a : St R.n, ((R.senderUtility a.2 : ℚ) : ℝ) * W (Fin.last R.n) 0 a 0

/-! ## Canonical enumerations and the encoded LP word -/

/-- All states, grid index major. -/
def stList (n : ℕ) : List (St n) :=
  (List.finRange (n + 2)).flatMap (fun g => (List.finRange (n + 1)).map (fun k => (g, k)))

/-- All `W` indices. -/
def wList (n : ℕ) : List (WIdx n) :=
  (List.finRange (n + 1)).flatMap fun j => (List.finRange (n + 1)).flatMap fun ξ =>
    (stList n).flatMap fun a => (List.finRange (n + 1)).map fun c => (j, ξ, a, c)

/-- All `Y` indices. -/
def yList (n : ℕ) : List (YIdx n) :=
  (List.finRange (n + 1)).flatMap fun j => (List.finRange n).flatMap fun ξ =>
    (stList n).flatMap fun a => (List.finRange (n + 1)).flatMap fun c =>
      (stList n).map fun b => (j, ξ, a, c, b)

/-- All variables: the value first, then the `W`s, then the `Y`s. -/
def varList (n : ℕ) : List (Var n) :=
  [Sum.inl ()] ++ (wList n).map (fun w => Sum.inr (Sum.inl w)) ++
    (yList n).map (fun y => Sum.inr (Sum.inr y))

/-- All equations. -/
def eqnList (n : ℕ) : List (Eqn n) :=
  ((List.finRange (n + 1)).flatMap fun j => (stList n).flatMap fun a =>
      (List.finRange (n + 1)).map fun c => Eqn.start j a c) ++
  ((List.finRange (n + 1)).flatMap fun j => (stList n).flatMap fun a =>
      (List.finRange (n + 1)).map fun c => Eqn.finish j a c) ++
  ((List.finRange (n + 1)).flatMap fun j => (List.finRange n).flatMap fun ξ =>
      (stList n).flatMap fun a => (List.finRange (n + 1)).map fun c => Eqn.out j ξ a c) ++
  ((List.finRange (n + 1)).flatMap fun j => (List.finRange n).flatMap fun ξ =>
      (stList n).flatMap fun a => (List.finRange (n + 1)).map fun c => Eqn.inn j ξ a c) ++
  ((yList n).map fun y => Eqn.ovf y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) ++
  ((List.finRange n).flatMap fun ξ => (stList n).map fun b => Eqn.law ξ b) ++
  ((List.finRange n).flatMap fun ξ => (stList n).map fun b => Eqn.mart ξ b) ++
  ((stList n).map fun a => Eqn.rootGrid a) ++
  [Eqn.prior true, Eqn.prior false, Eqn.obj]

/-- Inequality rows `(s, e)`: `s = true` is `∑ coef·x ≤ rhs`, `s = false` is `-∑ coef·x ≤ -rhs`. -/
def rowList (n : ℕ) : List (Bool × Eqn n) :=
  (eqnList n).flatMap fun e => [(true, e), (false, e)]

/-- Matrix entry of row `r` and variable `v` of the inequality-form program. -/
def entryZ (R : RawInstance) (r : Bool × Eqn R.n) (v : Var R.n) : ℤ :=
  if r.1 then coefZ R r.2 v else -coefZ R r.2 v

/-- Right-hand side of row `r` of the inequality-form program. -/
def rowRhsZ (R : RawInstance) (r : Bool × Eqn R.n) : ℤ :=
  if r.1 then rhsZ R r.2 else -rhsZ R r.2

/-- Objective coefficient: maximize the value variable. -/
def objZ {n : ℕ} (v : Var n) : ℤ :=
  match v with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- Sign, magnitude and denominator `1` of an integer (the reduced-rational code of `z`). -/
def encodeIntAsRat (z : ℤ) : List ℕ := [if z < 0 then 1 else 0, z.natAbs, 1]

/-- The LP `max {x_val : A x ≤ b, x ≥ 0}` encoded as: number of rows, number of variables,
row-major matrix, right-hand sides, objective; every number as sign, magnitude, denominator. -/
def lpWord (R : RawInstance) : List ℕ :=
  [(rowList R.n).length, (varList R.n).length] ++
    ((rowList R.n).flatMap fun r => (varList R.n).flatMap fun v => encodeIntAsRat (entryZ R r v)) ++
    ((rowList R.n).flatMap fun r => encodeIntAsRat (rowRhsZ R r)) ++
    ((varList R.n).flatMap fun v => encodeIntAsRat (objZ v))

end ForestPersuasion.Compact


