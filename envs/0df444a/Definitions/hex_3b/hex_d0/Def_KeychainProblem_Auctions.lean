-- Prove2me | Definitions.hex_3b.hex_d0.Def_KeychainProblem_Auctions
-- name    : KeychainProblem_Auctions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:14.408419+00:00
-- url     : https://prove2.me/theorems/3bd06800-7a6b-531e-9119-3c1f0e8c8972
-- title:
--   Set functions, XOS auctions with oracles, and (k-disjoint) antichain functions
-- statement:
--   Items $[m]$, buyers $[n]$; set functions $2^{[m]}\to\mathbb R$.
--
--   1. **XOS** (Definition 8): the maximum of finitely many (at least one) additive clauses with real coefficients of any sign; this is the published `CompDesignBFM.IsXOS`, reused. **Monotone** (Definition 9) and **normalized**, $f(\emptyset)=0$ (Definition 10). **Supporting prices** at $S$ (Definitions 8, 15): $p_i=0$ off $S$, $p(S)=f(S)$, $p(T)\le f(T)$ for all $T$.
--   2. $\mathrm{AC}(S)$ is the set of subsets of $S$ with pairwise disjoint type sets. The **$k$-disjoint antichain value** is $\max_{A_1,\dots,A_k\in\mathrm{AC}(S)} w(A_1\cup\dots\cup A_k)$. An **antichain function** (Definition 5) is the case $k=1$ with $w\ge0$ and laminar types; Definition 16 is general $k\ge1$.
--   3. **Combinatorial Auctions** (Definition 2): rational-valued normalized, monotone, XOS valuations, known to the algorithm only through value, demand (any maximizer of $v_i(D)-p(D)$ for prices $p\ge0$) and supporting-price oracles, all of whose answers have length $\le B$. The explicit input is $(n,m,B)$ in unary. An allocation gives each item to at most one buyer; welfare is $\sum_i v_i(S_i)$.
--   4. A **polynomial-time $(\alpha,\epsilon)$-approximation oracle algorithm** outputs, for every valid instance and every valid oracle, an allocation of welfare $\ge\alpha\cdot\mathrm{OPT}-\epsilon$ within the polynomial round and transcript bounds.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Definition 2 (p. 9), Definition 5 (p. 13), Definitions 8–10, 13–16 (pp. 34–35)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS

namespace KeychainProblem

/-!
# Set functions, oracles, XOS combinatorial auctions and (k-disjoint) antichain functions

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Definition 2 (p. 9), Definition 5 (p. 13), Definitions 8–10 (p. 34), Definitions 13–15
(p. 35), Definition 16 (p. 35).

**Formalization Note.**
* Items are `Fin m`, buyers `Fin n`; a set function is `Finset (Fin m) → ℝ` (Definition 2 writes
  `v_i : [m] → R≥0` for a set function on `2^[m]`; we read it as `2^[m] → R≥0`).
* XOS (Definition 8, first form): the maximum of finitely many (at least one) additive clauses
  with real weights, of any sign. This is the published `CompDesignBFM.IsXOS` (a finite family
  `I` of real clauses with `v S` the greatest clause value at every `S`), reused as is.
  Monotone (Definition 9) and normalized (Definition 10) as printed.
* Supporting prices of `f` at `S` (Definition 8, second form; Definition 15): `p_i = 0` off `S`,
  `p(S) = f(S)`, `p(T) ≤ f(T)` for all `T`.
* `AC(S)` (Definitions 5, 16): the subsets of `S` whose elements have pairwise disjoint type
  sets. The `k`-disjoint antichain value is the maximum over `A_1, …, A_k ∈ AC(S)` of
  `w(A_1 ∪ ⋯ ∪ A_k)` (a finite nonempty set: all `A_l = ∅`). An antichain function
  (Definition 5) is the case `k = 1` with weights `w ≥ 0` and laminar type sets over a finite
  ground set `T = Fin c`.
* A Combinatorial Auctions instance (Definition 2) is given to an algorithm only through its
  oracles. Its explicit part is `(n, m, B)` written in unary, where `B` bounds the length of
  every oracle answer (the bit size of the valuations, part of the input size in the bit
  model). Valuations are rational-valued, normalized, monotone and XOS (`CAInst.Valid`).
* Allocations: `a : Fin m → Option (Fin n)` gives each item to at most one buyer
  (`S_i = {j | a j = some i}`); unallocated items are allowed (Definition 2 writes a partition;
  by monotonicity this changes no optimum, and it keeps instances with `n = 0` buyers
  meaningful). Welfare `Σ_i v_i(S_i)`; `caOPT` its maximum (finite nonempty set).
* Queries and answers are codes: value `(0, i, S) ↦ v_i(S)`; demand `(1, i, p)` with prices
  `p ≥ 0` `↦` some `D ∈ argmax_D v_i(D) − p(D)` (Definition 14); supporting prices
  `(2, i, S) ↦` rational supporting prices of `v_i` at `S` (Definition 15). `ValidOracle I O`:
  `O` answers every well-formed query correctly (any maximizer / any supporting price vector
  may be returned) and every answer has length at most `B`; malformed queries get arbitrary
  answers.
* `CAApproxOracleAlg α ϵ next k`: the oracle algorithm `next` (see `OracleOutputs`) runs in
  polynomial time (`|x|^k + k` rounds and transcript length) on the input code `x` with every
  valid oracle of every valid instance, and outputs an allocation of welfare `≥ α · OPT − ϵ`.
-/

/-- Definition 9 (monotone set function). -/
def IsMonotoneSF {m : ℕ} (f : Finset (Fin m) → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), S ⊆ T → f S ≤ f T

/-- Definition 10 (normalized set function). -/
def IsNormalized {m : ℕ} (f : Finset (Fin m) → ℝ) : Prop :=
  f ∅ = 0

/-- Supporting prices `p` of `f` at `S` (Definitions 8 and 15). -/
def IsSupportingPrices {m : ℕ} (f : Finset (Fin m) → ℝ) (S : Finset (Fin m))
    (p : Fin m → ℝ) : Prop :=
  (∀ i, i ∉ S → p i = 0) ∧ ∑ i ∈ S, p i = f S ∧ ∀ T : Finset (Fin m), ∑ i ∈ T, p i ≤ f T

/-- `AC(S)`: subsets of `S` whose elements have pairwise disjoint type sets. -/
def IsAntichainIn {m : ℕ} {τ : Type} [DecidableEq τ] (T : Fin m → Finset τ)
    (S A : Finset (Fin m)) : Prop :=
  A ⊆ S ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T i ∩ T j = ∅

/-- The `k`-disjoint antichain value `max_{A_1, …, A_k ∈ AC(S)} w(A_1 ∪ ⋯ ∪ A_k)`
(Definition 16; `k = 1`: Definition 5). -/
noncomputable def kAntichainValue {m : ℕ} {τ : Type} [DecidableEq τ] (w : Fin m → ℝ)
    (T : Fin m → Finset τ) (k : ℕ) (S : Finset (Fin m)) : ℝ :=
  sSup {r : ℝ | ∃ A : Fin k → Finset (Fin m), (∀ l, IsAntichainIn T S (A l)) ∧
    r = ∑ i ∈ Finset.univ.biUnion A, w i}

/-- Definition 5: `f` is an antichain function (nonnegative weights, laminar type sets over a
finite ground set). -/
def IsAntichainFn {m : ℕ} (f : Finset (Fin m) → ℝ) : Prop :=
  ∃ (c : ℕ) (T : Fin m → Finset (Fin c)) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) ∧ IsLaminar T ∧ ∀ S, f S = kAntichainValue w T 1 S

/-- Definition 16: `f` is a `k`-disjoint antichain function (`k ≥ 1`). -/
def IsKAntichainFn {m : ℕ} (k : ℕ) (f : Finset (Fin m) → ℝ) : Prop :=
  0 < k ∧ ∃ (c : ℕ) (T : Fin m → Finset (Fin c)) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) ∧ IsLaminar T ∧ ∀ S, f S = kAntichainValue w T k S

/-- A Combinatorial Auctions instance (Definition 2): `n` buyers, `m` items, an answer-size
bound `B`, rational-valued valuations. -/
structure CAInst where
  n : ℕ
  m : ℕ
  B : ℕ
  v : Fin n → Finset (Fin m) → ℚ

namespace CAInst

/-- A valuation as a real set function. -/
def val (I : CAInst) (i : Fin I.n) : Finset (Fin I.m) → ℝ :=
  fun S => (I.v i S : ℝ)

/-- Every valuation is normalized, monotone and XOS. -/
def Valid (I : CAInst) : Prop :=
  ∀ i, IsNormalized (I.val i) ∧ IsMonotoneSF (I.val i) ∧ CompDesignBFM.IsXOS (I.val i)

/-- Bundle of buyer `i` under the allocation `a`. -/
def bundle (I : CAInst) (a : Fin I.m → Option (Fin I.n)) (i : Fin I.n) : Finset (Fin I.m) :=
  Finset.univ.filter (fun j => a j = some i)

/-- Welfare `Σ_i v_i(S_i)`. -/
def welfare (I : CAInst) (a : Fin I.m → Option (Fin I.n)) : ℝ :=
  ∑ i, I.val i (I.bundle a i)

/-- The optimal welfare. -/
noncomputable def opt (I : CAInst) : ℝ :=
  sSup {r : ℝ | ∃ a, I.welfare a = r}

/-- The explicit input of the instance: `n`, `m`, `B` in unary. -/
def inputCode (I : CAInst) : Code :=
  .list [unary I.n, unary I.m, unary I.B]

/-- Value query code `(0, i, S)`. -/
def valueQuery (I : CAInst) (i : Fin I.n) (S : Finset (Fin I.m)) : Code :=
  .list [.nat 0, .nat i.val, setCode S]

/-- Demand query code `(1, i, p)`. -/
def demandQuery (I : CAInst) (i : Fin I.n) (p : Fin I.m → ℚ) : Code :=
  .list [.nat 1, .nat i.val, ratVecCode p]

/-- Supporting-price query code `(2, i, S)`. -/
def supportQuery (I : CAInst) (i : Fin I.n) (S : Finset (Fin I.m)) : Code :=
  .list [.nat 2, .nat i.val, setCode S]

/-- `O` is a valid value, demand and supporting-price oracle for the valuations of `I`
(Definitions 13–15) whose answers have length at most `B`. -/
def ValidOracle (I : CAInst) (O : List Bool → List Bool) : Prop :=
  (∀ i S, O (I.valueQuery i S).enc = (Code.rat (I.v i S)).enc) ∧
  (∀ i (p : Fin I.m → ℚ), (∀ j, 0 ≤ p j) →
    ∃ D : Finset (Fin I.m), O (I.demandQuery i p).enc = (setCode D).enc ∧
      ∀ D' : Finset (Fin I.m),
        I.val i D' - ∑ j ∈ D', (p j : ℝ) ≤ I.val i D - ∑ j ∈ D, (p j : ℝ)) ∧
  (∀ i S, ∃ q : Fin I.m → ℚ, O (I.supportQuery i S).enc = (ratVecCode q).enc ∧
      IsSupportingPrices (I.val i) S (fun j => (q j : ℝ))) ∧
  (∀ x, (O x).length ≤ I.B)

end CAInst

/-- Code of an allocation. -/
def allocCode {n m : ℕ} (a : Fin m → Option (Fin n)) : Code :=
  .list (List.ofFn (fun j => optCode (a j)))

/-- `next` (with exponent `k`) is a polynomial-time `(α, ϵ)`-approximation oracle algorithm for
Combinatorial Auctions with XOS valuations. -/
def CAApproxOracleAlg (α ϵ : ℝ) (next : List Bool → List Bool) (k : ℕ) : Prop :=
  PolyTime next ∧ ∀ I : CAInst, I.Valid → ∀ O : List Bool → List Bool, I.ValidOracle O →
    ∃ a : Fin I.m → Option (Fin I.n),
      OracleOutputs next O I.inputCode.enc (I.inputCode.enc.length ^ k + k) (allocCode a).enc ∧
        α * I.opt - ϵ ≤ I.welfare a

end KeychainProblem


