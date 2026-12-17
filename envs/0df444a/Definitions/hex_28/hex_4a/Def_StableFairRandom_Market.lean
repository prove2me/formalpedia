-- Prove2me | Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
-- name    : StableFairRandom_Market
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:33.529603+00:00
-- url     : https://prove2.me/theorems/284ab458-2123-5f70-b05b-5f380c12f1e7
-- title:
--   Two-sided discrete-concave market, ex post / ex ante stability, fairness and lottery allocations
-- statement:
--   A **market** $(I,J,(v_k)_{k\in I\cup J})$ (p. 5): finite sets of workers $I$ and firms $J$, pairs $A=I\times J$, a fixed $q\in\mathbb Z_{++}$, worker valuations $v_i:\mathbb Z^{J}\to\mathbb R\cup\{-\infty\}$ and firm valuations $v_j:\mathbb Z^{I}\to\mathbb R\cup\{-\infty\}$. Standing assumptions: $\mathrm{dom}(v_k)\subseteq\{0,\dots,q\}^{A_k}$ and $v_k(0)=0$ (`IsValid`); every $v_k$ M♮-concave (`IsMNat`, Definition 2.1 via the published `ConstrainedTrading.MNatConcave`).
--
--   * **Feasible deterministic allocation** $x\in\mathbb Z^A_+$: $x_k\in\mathrm{dom}(v_k)$ for every $k$ (the finite set $M$).
--   * **Ex post stable** (Definition 2.2): feasible, $x_k\in\mathcal C_k(x_k)$ for every $k$, and for every $(i,j)$, $x_i\in\mathcal C_i(x_i\vee q\chi_j)$ or $x_j\in\mathcal C_j(x_j\vee q\chi_i)$.
--   * **Feasible fractional allocation** $\pi\in\mathbb R^A_+$: $\bar v_k(\pi_k)>-\infty$ for every $k$.
--   * **Ex ante stable** (Definition 2.3): feasible, $\pi_k\in\bar C_k(\pi_k)$, and for every $(i,j)$, $\pi_i\in\bar C_i(\pi_i\vee q\chi_j)$ or $\pi_j\in\bar C_j(\pi_j\vee q\chi_i)$.
--   * **No ex ante discrimination among workers** (Definition 2.5): feasible, and no $i\in I$, $i'\in I\cup\{\varnothing\}$, $j\in J$, $j'\in J\cup\{\varnothing\}$, $\varepsilon>0$ with $\bar v_i(\pi_i+\varepsilon(\chi_j-\chi_{j'}))>\bar v_i(\pi_i)$, $\bar v_j(\pi_j+\varepsilon(\chi_i-\chi_{i'}))=\bar v_j(\pi_j)$, and $\pi_{ij}<\pi_{i'j}$ if $i'\in I$.
--   * **No ex ante discrimination among firms** (Definition 2.6): the same with $=$ for the worker, $>$ for the firm, and $\pi_{ij}<\pi_{ij'}$ if $j'\in J$.
--   * **Ex ante indifference neutral** (Definition 2.7): no such tuple with $=$ on both sides, $\pi_{ij}<\pi_{i'j}$ if $i'\in I$ and $\pi_{ij}<\pi_{ij'}$ if $j'\in J$.
--   * **Doubly-strong ex ante stable** (Definition 2.8): all four of the above.
--   * **Lottery allocation** $\lambda\in\Delta(M)$; it **induces** $\pi$ if $\sum_x\lambda_x x=\pi$; it is **utility-preserving** for $\pi$ if $\sum_x\lambda_x v_k(x_k)=\bar v_k(\pi_k)$ for all $k$ (Proposition 3.10's display); **ex post stable** if every $x$ in its support is stable.
--
--   **Formalization Note** Worker $i$'s bundle is the row $x_i$ ($A_i$ identified with $J$), firm $j$'s the column $x_j$ ($A_j$ identified with $I$), as the paper identifies $A_k$ with $k$'s partners. $q\chi_j$ is `Pi.single j q`, $\vee$ is the pointwise maximum. $\bar v_k$ is `ConstrainedTrading.concaveExt v_k`, which is $-\infty$ at every vector with a negative coordinate or outside $\mathrm{conv}\,\mathrm{dom}\,v_k$, so the perturbed points of Definitions 2.5–2.7 are not restricted to stay feasible ($>$ and $=$ then fail there, as on the page). $i'\in I\cup\{\varnothing\}$ is `Option I`.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Section 2 (Definitions 2.1–2.8) and Proposition 3.10, pp. 5–7, 13

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_2e.hex_b5.Def_StableFairRandom_Lottery

/-!
# The two-sided discrete-concave market, stability, fairness and lottery allocations

Imamura and Kawase, *Stable and Fair Random Allocations in a Two-Sided Discrete-Concave
Market*, arXiv:2606.18574v2: Section 2.1 (market, p. 5), Definition 2.2 (ex post stability,
p. 5), Section 2.3 (concave closure, feasibility, lottery allocations, p. 6), Definition 2.3
(ex ante stability, p. 6), Definitions 2.5–2.8 (fairness, doubly-strong ex ante stability,
p. 7) and the utility-preservation display of Proposition 3.10 (p. 13).

**Formalization Note.**
* Workers `I`, firms `J` (finite types, either may be empty); pairs `A = I × J`. An
  allocation is a matrix `x : I → J → ℤ` (deterministic) or `π : I → J → ℝ` (fractional).
  Worker `i`'s bundle `x_i = x|_{A_i}` is the row `x i : J → ℤ` (`A_i = {i} × J` identified
  with `J`); firm `j`'s bundle is the column `col x j : I → ℤ` (`A_j` identified with `I`), as
  the paper does ("which we identify with her potential partners", p. 5).
* Valuations take values in `WithBot ℝ`, `⊥` being `−∞`; M♮-concavity is the published
  `ConstrainedTrading.MNatConcave` (Definition 2.1 exactly: exchange with `b ∈ supp⁻ ∪ {∅}`,
  no nonemptiness clause). Concave closures `v̄_k` are the published
  `ConstrainedTrading.concaveExt`, an `EReal` value that is `−∞` off `conv dom v_k` and at every
  vector with a negative coordinate, so the perturbed points of Definitions 2.5–2.7 are never
  restricted to stay feasible.
* `qχ_j` is `Pi.single j q`; `x ∨ y` is the pointwise `x ⊔ y`; `i′ ∈ I ∪ {∅}` is
  `i' : Option I` with `chiOpt none = 0`.
* A lottery allocation is a finitely supported `lam : (I → J → ℤ) →₀ ℝ` with nonnegative
  weights summing to one, supported on feasible deterministic allocations (the finite set `M`).
-/

namespace StableFairRandom

open ConstrainedTrading

/-- A **market** `(I, J, (v_k)_{k ∈ I ∪ J})` with its fixed positive integer `q` (Section 2.1,
p. 5): worker valuations `vW i : ℤ^J → ℝ ∪ {−∞}` and firm valuations `vF j : ℤ^I → ℝ ∪ {−∞}`.
The standing assumptions are the predicates `Market.IsValid` and `Market.IsMNat`. -/
structure Market (I J : Type*) where
  q : ℕ
  vW : I → (J → ℤ) → WithBot ℝ
  vF : J → (I → ℤ) → WithBot ℝ

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Standing assumptions of Section 2.1 (p. 5): `q ∈ ℤ_{++}`, `dom(v_k) ⊆ {0,…,q}^{A_k}` and
`v_k(0) = 0` for every agent `k`. -/
def Market.IsValid (M : Market I J) : Prop :=
  0 < M.q ∧ (∀ i, DomInBox M.q (M.vW i) ∧ M.vW i 0 = 0) ∧
    (∀ j, DomInBox M.q (M.vF j) ∧ M.vF j 0 = 0)

/-- Every agent's valuation is M♮-concave (Definition 2.1, p. 5). -/
def Market.IsMNat (M : Market I J) : Prop :=
  (∀ i, MNatConcave (M.vW i)) ∧ ∀ j, MNatConcave (M.vF j)

/-- A **feasible deterministic allocation** (Section 2.2, p. 5): `x ∈ ℤ^A_+` with
`x_k ∈ dom(v_k)` for every agent `k`; these form the finite set `M`. -/
def Market.IsFeasibleInt (M : Market I J) (x : I → J → ℤ) : Prop :=
  0 ≤ x ∧ (∀ i, M.vW i (x i) ≠ ⊥) ∧ ∀ j, M.vF j (col x j) ≠ ⊥

/-- **Ex post stability** (Definition 2.2, p. 5): a feasible `x` with `x_k ∈ 𝒞_k(x_k)` for
every agent and, for every pair `(i, j)`, `x_i ∈ 𝒞_i(x_i ∨ qχ_j)` or `x_j ∈ 𝒞_j(x_j ∨ qχ_i)`. -/
def Market.IsStableInt (M : Market I J) (x : I → J → ℤ) : Prop :=
  M.IsFeasibleInt x ∧
    (∀ i, x i ∈ detChoice (M.vW i) (x i)) ∧
    (∀ j, col x j ∈ detChoice (M.vF j) (col x j)) ∧
    ∀ i j, x i ∈ detChoice (M.vW i) (x i ⊔ Pi.single j (M.q : ℤ)) ∨
      col x j ∈ detChoice (M.vF j) (col x j ⊔ Pi.single i (M.q : ℤ))

/-- A **feasible fractional allocation** (Section 2.3, p. 6): `π ∈ ℝ^A_+` with
`π_k ∈ dom(v̄_k)`, i.e. `v̄_k(π_k) > −∞`, for every agent `k`. -/
def Market.IsFeasibleFrac (M : Market I J) (π : I → J → ℝ) : Prop :=
  0 ≤ π ∧ (∀ i, concaveExt (M.vW i) (π i) ≠ ⊥) ∧ ∀ j, concaveExt (M.vF j) (col π j) ≠ ⊥

/-- **Ex ante stability** (Definition 2.3, p. 6): a feasible fractional `π` with
`π_k ∈ C̄_k(π_k)` for every agent and, for every pair, `π_i ∈ C̄_i(π_i ∨ qχ_j)` or
`π_j ∈ C̄_j(π_j ∨ qχ_i)`. -/
def Market.ExAnteStable (M : Market I J) (π : I → J → ℝ) : Prop :=
  M.IsFeasibleFrac π ∧
    (∀ i, π i ∈ fracChoice (M.vW i) (π i)) ∧
    (∀ j, col π j ∈ fracChoice (M.vF j) (col π j)) ∧
    ∀ i j, π i ∈ fracChoice (M.vW i) (π i ⊔ Pi.single j (M.q : ℝ)) ∨
      col π j ∈ fracChoice (M.vF j) (col π j ⊔ Pi.single i (M.q : ℝ))

/-- **No ex ante discrimination among workers** (Definition 2.5, p. 7): `π` is feasible and
there are no `i ∈ I`, `i′ ∈ I ∪ {∅}`, `j ∈ J`, `j′ ∈ J ∪ {∅}`, `ε > 0` with
`v̄_i(π_i + ε(χ_j − χ_{j′})) > v̄_i(π_i)`, `v̄_j(π_j + ε(χ_i − χ_{i′})) = v̄_j(π_j)` and
`π_{ij} < π_{i′j}` if `i′ ∈ I`. -/
def Market.NoDiscWorkers (M : Market I J) (π : I → J → ℝ) : Prop :=
  M.IsFeasibleFrac π ∧
    ¬ ∃ (i : I) (i' : Option I) (j : J) (j' : Option J) (ε : ℝ), 0 < ε ∧
      concaveExt (M.vW i) (π i) < concaveExt (M.vW i) (π i + ε • (chiOpt (some j) - chiOpt j')) ∧
      concaveExt (M.vF j) (col π j + ε • (chiOpt (some i) - chiOpt i')) =
        concaveExt (M.vF j) (col π j) ∧
      (∀ i₀, i' = some i₀ → π i j < π i₀ j)

/-- **No ex ante discrimination among firms** (Definition 2.6, p. 7): as Definition 2.5 with
`=` on the worker's side, `>` on the firm's side and `π_{ij} < π_{ij′}` if `j′ ∈ J`. -/
def Market.NoDiscFirms (M : Market I J) (π : I → J → ℝ) : Prop :=
  M.IsFeasibleFrac π ∧
    ¬ ∃ (i : I) (i' : Option I) (j : J) (j' : Option J) (ε : ℝ), 0 < ε ∧
      concaveExt (M.vW i) (π i + ε • (chiOpt (some j) - chiOpt j')) = concaveExt (M.vW i) (π i) ∧
      concaveExt (M.vF j) (col π j) <
        concaveExt (M.vF j) (col π j + ε • (chiOpt (some i) - chiOpt i')) ∧
      (∀ j₀, j' = some j₀ → π i j < π i j₀)

/-- **Ex ante indifference neutrality** (Definition 2.7, p. 7): no `i, i′, j, j′, ε > 0` with
equality on both sides, `π_{ij} < π_{i′j}` if `i′ ∈ I` and `π_{ij} < π_{ij′}` if `j′ ∈ J`. -/
def Market.IndiffNeutral (M : Market I J) (π : I → J → ℝ) : Prop :=
  M.IsFeasibleFrac π ∧
    ¬ ∃ (i : I) (i' : Option I) (j : J) (j' : Option J) (ε : ℝ), 0 < ε ∧
      concaveExt (M.vW i) (π i + ε • (chiOpt (some j) - chiOpt j')) = concaveExt (M.vW i) (π i) ∧
      concaveExt (M.vF j) (col π j + ε • (chiOpt (some i) - chiOpt i')) =
        concaveExt (M.vF j) (col π j) ∧
      (∀ i₀, i' = some i₀ → π i j < π i₀ j) ∧
      (∀ j₀, j' = some j₀ → π i j < π i j₀)

/-- **Doubly-strong ex ante stability** (Definition 2.8, p. 7): a feasible fractional
allocation that is ex ante stable, has no ex ante discrimination among firms or among workers,
and is ex ante indifference neutral. -/
def Market.DSEAS (M : Market I J) (π : I → J → ℝ) : Prop :=
  M.ExAnteStable π ∧ M.NoDiscFirms π ∧ M.NoDiscWorkers π ∧ M.IndiffNeutral π

/-- A **lottery allocation** `λ ∈ Δ(M)` (Section 2.3, p. 6): a finitely supported probability
distribution over feasible deterministic allocations. -/
def Market.IsLottery (M : Market I J) (lam : (I → J → ℤ) →₀ ℝ) : Prop :=
  IsDistribution lam ∧ ∀ x ∈ lam.support, M.IsFeasibleInt x

/-- `λ` **induces** (implements, decomposes) `π` (p. 6): `Σ_x λ_x x = π`. -/
def Induces (lam : (I → J → ℤ) →₀ ℝ) (π : I → J → ℝ) : Prop :=
  ∀ i j, (lam.sum fun x w => w * (x i j : ℝ)) = π i j

/-- `λ` **delivers every agent her concave-closure utility** (Proposition 3.10's display,
p. 13; "utility-preserving"): `Σ_x λ_x v_k(x_k) = v̄_k(π_k)` for every `k ∈ I ∪ J`. -/
def Market.UtilityPreserving (M : Market I J) (lam : (I → J → ℤ) →₀ ℝ) (π : I → J → ℝ) :
    Prop :=
  (∀ i, lotteryValue (fun x : I → J → ℤ => M.vW i (x i)) lam = concaveExt (M.vW i) (π i)) ∧
    ∀ j, lotteryValue (fun x : I → J → ℤ => M.vF j (col x j)) lam =
      concaveExt (M.vF j) (col π j)

/-- A lottery is **ex post stable** (p. 6) if every allocation in its support is stable. -/
def Market.IsExPostStable (M : Market I J) (lam : (I → J → ℤ) →₀ ℝ) : Prop :=
  ∀ x ∈ lam.support, M.IsStableInt x

end StableFairRandom


