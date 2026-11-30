-- Prove2me | Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
-- name    : CryptologyCity_DLogGames
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-28T00:29:49.088435+00:00
-- url     : https://prove2.me/theorems/07cbb16e-e56f-4604-b934-1edbd7b8697c
-- title:
--   Cryptology City: DLOG, CDH, DDH and OMDL games over a cyclic group
-- statement:
--   Games for the discrete-logarithm family over one fixed cyclic group, as on Cryptology City.
--
--   - `IsCyclicGroupOfOrder g p`: $g$ has order $p$ and generates $G$. For $x \in \mathbb Z_p$, $g^x$ is `g ^ x.val`, with `x.val` $\in \{0,\dots,p-1\}$.
--   - `dlogOf g p Z`: an exponent $z$ with $g^z = Z$ if one exists, and $0$ otherwise. It is unique when $g$ generates $G$.
--   - **DLOG game.** $x \leftarrow \mathbb Z_p$, $\hat x \leftarrow \mathcal A(g^x)$, win iff $\hat x = x$. $\mathrm{Adv}^{\mathrm{dl}}$ is the winning probability.
--   - **CDH game.** $x, y \leftarrow \mathbb Z_p$, $\hat Z \leftarrow \mathcal A(g^x, g^y)$, win iff $\hat Z = g^{xy}$. $\mathrm{Adv}^{\mathrm{cdh}}$ is the winning probability.
--   - **DDH game.** $x, y, z \leftarrow \mathbb Z_p$, $b \leftarrow \{0,1\}$, $\hat b \leftarrow \mathcal A(g^x, g^y, Z_b)$ with $Z_0 = g^{xy}$ and $Z_1 = g^z$, win iff $\hat b = b$. Here $b = 0$ is `false`, and $\mathrm{Adv}^{\mathrm{ddh}} = |2\Pr[\text{win}] - 1|$ in $\mathbb R$.
--   - **Query trees.** A deterministic oracle algorithm either stops with an output or queries $q$ and continues as a function of the answer. `run` returns the output and the number of queries made. `queryAll` asks a list of queries in order.
--   - **OMDL game with $\ell$ queries.** $x_0, \dots, x_\ell \leftarrow \mathbb Z_p$. The adversary receives $(g^{x_i})_i$ and outputs a random query tree, which runs against the oracle `dlogOf g p`. It wins iff it made at most $\ell$ queries and its output is $(x_0, \dots, x_\ell)$.
--   - `omdlOfDLog ℓ A`: query $X_0, \dots, X_{\ell-1}$, run $\mathcal A(X_\ell)$, and output the answers followed by $\mathcal A$'s output.
--
--   All samples are uniform and independent, and adversaries are arbitrary `PMF`-valued functions.
-- source:
--   Cryptology City, https://cryptology.city/Assumptions/discrete-logarithm (Assumption; One-more Discrete Logarithm), https://cryptology.city/Assumptions/computational-diffie-hellman (Assumption), https://cryptology.city/Assumptions/decisional-diffie-hellman (Assumption).

import Mathlib.Probability.Distributions.Uniform
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Cryptology City: discrete-logarithm and Diffie–Hellman games

Concrete-security games over one fixed finite cyclic group, following the
assumption pages of Cryptology City:
<https://cryptology.city/Assumptions/discrete-logarithm>,
<https://cryptology.city/Assumptions/computational-diffie-hellman>,
<https://cryptology.city/Assumptions/decisional-diffie-hellman>.

* The group is a `Group G` with a distinguished `g : G` and an order `p : ℕ`;
  `IsCyclicGroupOfOrder g p` says `g` generates `G` and has order `p`.
* Exponents are elements of `ZMod p`; the group element $g^x$ is
  `g ^ x.val`, where `x.val ∈ {0, …, p - 1}` is the canonical representative.
* An adversary is an arbitrary randomized function (a `PMF`-valued function)
  of its inputs. The group description `(G, g, p)` is fixed, so it is not
  passed explicitly. No efficiency bound is imposed.
* A game is a `PMF Bool`; it outputs `true` when the adversary wins.
* For DDH the challenge bit `b : Bool` encodes the wiki's `b ∈ {0, 1}` with
  `false ↔ 0` (real tuple) and `true ↔ 1` (random tuple).
-/

open scoped ENNReal

namespace CryptologyCity

section Group

variable {G : Type*} [Group G]

/-- `g` generates `G` and has order `p`: the description `(G, g, p)` of a
cyclic group of order `p` with generator `g`. -/
structure IsCyclicGroupOfOrder (g : G) (p : ℕ) : Prop where
  /-- Every element of `G` is an integer power of `g`. -/
  generates : ∀ x : G, x ∈ Subgroup.zpowers g
  /-- `g` has order `p`. -/
  orderOf_eq : orderOf g = p

/-- The discrete logarithm of `Z` to the base `g`, as an exponent in `ZMod p`:
some `z` with `g ^ z.val = Z` if one exists, and `0` otherwise. When
`IsCyclicGroupOfOrder g p` holds with `p ≠ 0`, such a `z` exists and is unique. -/
noncomputable def dlogOf (g : G) (p : ℕ) (Z : G) : ZMod p := by
  classical
  exact if h : ∃ z : ZMod p, g ^ z.val = Z then h.choose else 0

end Group

/-! ## DLOG -/

section DLog

variable {G : Type*} [Group G]

/-- A DLOG adversary receives `X = g^x` and outputs a guess for `x`. -/
abbrev DLogAdversary (G : Type*) (p : ℕ) := G → PMF (ZMod p)

/-- $\mathrm{Game}^{\mathrm{dl}}$: sample `x ← ZMod p` uniformly, run the
adversary on `X = g^x`, and output whether its answer equals `x`. -/
noncomputable def dlogGame (g : G) (p : ℕ) [NeZero p] (A : DLogAdversary G p) :
    PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (A (g ^ x.val)).bind fun x' =>
      PMF.pure (decide (x' = x))

/-- $\mathrm{Adv}^{\mathrm{dl}}_{\mathcal A} := \Pr[\mathrm{Game}^{\mathrm{dl}}_{\mathcal A} = 1]$. -/
noncomputable def dlogAdv (g : G) (p : ℕ) [NeZero p] (A : DLogAdversary G p) : ℝ≥0∞ :=
  dlogGame g p A true

end DLog

/-! ## CDH -/

section CDH

variable {G : Type*} [Group G] [DecidableEq G]

/-- A CDH adversary receives `X = g^x` and `Y = g^y` and outputs a guess for
`g^{xy}`. -/
abbrev CDHAdversary (G : Type*) := G → G → PMF G

/-- $\mathrm{Game}^{\mathrm{cdh}}$: sample `x, y ← ZMod p` uniformly and
independently, run the adversary on `(g^x, g^y)`, and output whether its answer
equals `g^{xy}`, where `xy` is the product in `ZMod p`. -/
noncomputable def cdhGame (g : G) (p : ℕ) [NeZero p] (A : CDHAdversary G) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (PMF.uniformOfFintype (ZMod p)).bind fun y =>
      (A (g ^ x.val) (g ^ y.val)).bind fun Z =>
        PMF.pure (decide (Z = g ^ (x * y).val))

/-- $\mathrm{Adv}^{\mathrm{cdh}}_{\mathcal A} := \Pr[\mathrm{Game}^{\mathrm{cdh}}_{\mathcal A} = 1]$. -/
noncomputable def cdhAdv (g : G) (p : ℕ) [NeZero p] (A : CDHAdversary G) : ℝ≥0∞ :=
  cdhGame g p A true

end CDH

/-! ## DDH -/

section DDH

variable {G : Type*} [Group G]

/-- A DDH adversary receives `(X, Y, Z)` and outputs a guess for the challenge
bit (`false` for "real", `true` for "random"). -/
abbrev DDHAdversary (G : Type*) := G → G → G → PMF Bool

/-- $\mathrm{Game}^{\mathrm{ddh}}$: sample `x, y, z ← ZMod p` and a bit
`b ← Bool` uniformly and independently, set `Z_0 = g^{xy}` (real) and
`Z_1 = g^z` (random), run the adversary on `(g^x, g^y, Z_b)`, and output whether
its guess equals `b`. -/
noncomputable def ddhGame (g : G) (p : ℕ) [NeZero p] (A : DDHAdversary G) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (PMF.uniformOfFintype (ZMod p)).bind fun y =>
      (PMF.uniformOfFintype (ZMod p)).bind fun z =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (A (g ^ x.val) (g ^ y.val) (if b then g ^ z.val else g ^ (x * y).val)).bind
            fun b' => PMF.pure (decide (b' = b))

/-- $\mathrm{Adv}^{\mathrm{ddh}}_{\mathcal A} :=
\left|2\Pr[\mathrm{Game}^{\mathrm{ddh}}_{\mathcal A} = 1] - 1\right|$. -/
noncomputable def ddhAdv (g : G) (p : ℕ) [NeZero p] (A : DDHAdversary G) : ℝ :=
  |2 * (ddhGame g p A true).toReal - 1|

end DDH

/-! ## OMDL -/

/-- A deterministic oracle algorithm with queries in `Q`, answers in `R` and
output in `α`: either it stops with an output, or it makes a query and continues
as a function of the answer. -/
inductive QueryTree (Q R α : Type*) where
  /-- Stop and output `a`. -/
  | done (a : α) : QueryTree Q R α
  /-- Query the oracle on `q` and continue with `k` applied to the answer. -/
  | query (q : Q) (k : R → QueryTree Q R α) : QueryTree Q R α

namespace QueryTree

variable {Q R α : Type*}

/-- Run a query tree against the oracle `O`, returning its output and the
number of oracle queries it made. -/
def run (O : Q → R) : QueryTree Q R α → α × ℕ
  | done a => (a, 0)
  | query q k => ((k (O q)).run O).map id (· + 1)

/-- Query `qs 0, qs 1, …, qs (n - 1)` in order, then output `k` applied to the
vector of answers. -/
def queryAll : (n : ℕ) → (Fin n → Q) → ((Fin n → R) → α) → QueryTree Q R α
  | 0, _, k => done (k Fin.elim0)
  | n + 1, qs, k =>
      query (qs 0) fun r => queryAll n (fun i => qs i.succ) fun rs => k (Fin.cons r rs)

end QueryTree

section OMDL

variable {G : Type*} [Group G]

/-- An OMDL adversary for `ℓ + 1` challenges receives `(X_0, …, X_ℓ)` and
outputs a randomized oracle algorithm that queries a discrete-logarithm oracle
on group elements and outputs guesses for all `ℓ + 1` discrete logarithms.
A randomized oracle algorithm is a distribution over deterministic query
trees, its coins being sampled up front. -/
abbrev OMDLAdversary (G : Type*) (p ℓ : ℕ) :=
  (Fin (ℓ + 1) → G) → PMF (QueryTree G (ZMod p) (Fin (ℓ + 1) → ZMod p))

/-- $\mathrm{Game}^{\mathrm{om\text{-}dl}}_{\ell}$: sample `x_0, …, x_ℓ ← ZMod p`
uniformly and independently, run the adversary on `(g^{x_0}, …, g^{x_ℓ})` with
the oracle `Z ↦ dlogOf g p Z`, and output whether it made at most `ℓ` queries and
recovered every `x_i`. -/
noncomputable def omdlGame (g : G) (p : ℕ) [NeZero p] (ℓ : ℕ) (A : OMDLAdversary G p ℓ) :
    PMF Bool :=
  (PMF.uniformOfFintype (Fin (ℓ + 1) → ZMod p)).bind fun xs =>
    (A fun i => g ^ (xs i).val).bind fun T =>
      PMF.pure (decide ((T.run (dlogOf g p)).2 ≤ ℓ ∧ (T.run (dlogOf g p)).1 = xs))

/-- $\mathrm{Adv}^{\mathrm{om\text{-}dl}}_{\mathcal A,\ell} :=
\Pr[\mathrm{Game}^{\mathrm{om\text{-}dl}}_{\mathcal A,\ell} = 1]$. -/
noncomputable def omdlAdv (g : G) (p : ℕ) [NeZero p] (ℓ : ℕ) (A : OMDLAdversary G p ℓ) :
    ℝ≥0∞ :=
  omdlGame g p ℓ A true

/-- The reduction of `omdl-to-prime-order-dlog`: given a DLOG adversary `A`,
query the DL oracle on `X_0, …, X_{ℓ-1}`, run `A` on `X_ℓ`, and output the
oracle's answers followed by `A`'s answer. -/
noncomputable def omdlOfDLog {p : ℕ} (ℓ : ℕ) (A : DLogAdversary G p) : OMDLAdversary G p ℓ :=
  fun Xs => (A (Xs (Fin.last ℓ))).map fun x' =>
    QueryTree.queryAll ℓ (fun i => Xs i.castSucc) fun zs => Fin.lastCases x' zs

end OMDL

end CryptologyCity


