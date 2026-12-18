-- Prove2me | Definitions.hex_2d.hex_26.Def_EqualPay_Alg6
-- name    : EqualPay_Alg6
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:16.340408+00:00
-- url     : https://prove2.me/theorems/2d261e88-e63e-560d-ade0-790f0c45a620
-- title:
--   Algorithm 6 (binary actions, XOS, BEST objectives) and its candidate set
-- statement:
--   For a binary-action instance (agents = actions = $[n]$): $A'=\{i: c_i\le f(\{i\})/2\}$ (the paper's $c_i/f(\{i\})\le1/2$ with $0/0=0$, $c/0=\infty$); $y_j=2^j\max_{i\in A'}f(\{i\})$; prices $p_i=\max(c_ik/2,\,y_j/(2k))$. A **run of Algorithm 6**: for every $k=8,\dots,n$ and $j=0,\dots,\lfloor\log_2n\rfloor$, $T$ is a demand bundle at $p$, $U\subseteq T$ has $|U|=\min(|T|,\lfloor k/8\rfloor)$, $V$ is a demand bundle at prices $c_ik/4$ on $U$ and $\infty$ off $U$ (Lemma 2.6 with $\gamma=2$ for the contract $\alpha^{eq}(2/k,T)$). The **candidates** are $(\alpha^{eq}(c_i/f(\{i\}),\{i\}),\{i\})$ for every $i$ with $c_i\le f(\{i\})$, $(\alpha^{eq}(0,[n]),\{i:c_i=0\})$ and $(\alpha^{eq}(4/k,V),V)$ for all $k,j$; the output maximizes $\varphi$ over the candidates.
--
--   **Formalization Note** (declared repairs) Candidates $(\alpha^{eq}(c_i/f(\{i\}),\{i\}),\{i\})$ whose payment is not in $[0,1]$ are left out (the proofs use them only for $i\in A'$). In line 9 the agents outside $U$ are priced out even at zero cost, so $V\subseteq U$ and $|V|\le\lfloor k/8\rfloor$, as the proof of Lemma D.2 uses; Lemma 2.6's $0/0=0$ would let unpaid zero-cost agents into $V$, which $\alpha^{eq}(4/k,V)$ would then pay.
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Algorithm 6, p. 40; Lemma D.2, p. 39

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

variable {n : ℕ}

/-- `A' = {i ∈ [n] | c_i/f({i}) ≤ 1/2}` (line 1 of Algorithm 6), with the paper's `0/0 = 0` and `c/0 = ∞`
(`c > 0`), written `c_i ≤ f({i})/2`. -/
noncomputable def alg6Aprime (I : Instance n n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => I.c i ≤ I.f {i} / 2

/-- `y = 2^j · max_{i ∈ A'} f({i})` (line 5; `0` if `A' = ∅`). -/
noncomputable def alg6Y (I : Instance n n) (j : ℕ) : ℝ := 2 ^ j * maxOn (fun i => I.f {i}) (alg6Aprime I)

/-- The prices `p_i = max(c_i k/2, y/(2k))` of line 6. -/
noncomputable def alg6Prices (I : Instance n n) (k j : ℕ) : Fin n → ℝ :=
  fun i => max (I.c i * k / 2) (alg6Y I j / (2 * k))

/-- The prices of the demand query of Lemma 2.6 in line 9 (`γ = 2`, contract `α^eq(4/k, U)`): `c_i k/4` for
`i ∈ U`, and `∞` (represented by `2`, see `sharePrices`) for `i ∉ U`.

**Formalization Note** (declared repair) Lemma 2.6 prices an unpaid zero-cost action at `0/0 = 0`; the proof of
Lemma D.2 (p. 39) uses `|V| ≤ ⌊k/8⌋`, i.e. `V ⊆ U`, which needs every agent outside `U` priced out. -/
noncomputable def alg6PricesV (U : Finset (Fin n)) (I : Instance n n) (k : ℕ) : Fin n → ℝ :=
  fun i => if i ∈ U then I.c i * k / 4 else 2

/-- The internal choices of a run of Algorithm 6 (indexed by `k` and `j`) and its output pair. -/
structure Alg6Trace (n : ℕ) where
  /-- The demand bundle `T` of line 7. -/
  T : ℕ → ℕ → Finset (Fin n)
  /-- The subset `U` of line 8. -/
  U : ℕ → ℕ → Finset (Fin n)
  /-- `V` of line 9. -/
  V : ℕ → ℕ → Finset (Fin n)
  /-- The returned contract. -/
  outα : Fin n → ℝ
  /-- The returned profile. -/
  outS : Finset (Fin n)

/-- The candidate set `C` at the end of a run of Algorithm 6 (lines 2 and 10): the pairs
`(α^eq(c_i/f({i}), {i}), {i})` for the agents with `c_i/f({i}) ∈ [0, 1]`, the pair `(α^eq(0, [n]), {i | c_i = 0})`,
and `(α^eq(4/k, V), V)` for every `k = 8, …, n` and `j = 0, …, ⌊log₂ n⌋`.

**Formalization Note** (declared convention) A pair `(α^eq(c_i/f({i}), {i}), {i})` with `f({i}) = 0 < c_i` or
`c_i > f({i})` is not a contract and is left out (the proofs use these pairs only for `i ∈ A'`). -/
def Alg6Trace.candidates (tr : Alg6Trace n) (I : Instance n n) : Set ((Fin n → ℝ) × Finset (Fin n)) :=
  {x | (∃ i, I.c i ≤ I.f {i} ∧ x = (alphaEq (I.c i / I.f {i}) {i}, {i})) ∨
       x = (alphaEq 0 Finset.univ, Finset.univ.filter fun i => I.c i = 0) ∨
       (∃ k j, 8 ≤ k ∧ k ≤ n ∧ j ≤ Nat.log 2 n ∧ x = (alphaEq (4 / (k : ℝ)) (tr.V k j), tr.V k j))}

/-- `tr` is a run of **Algorithm 6** ("An `O(1)`-approximation for the optimal equal-pay contract under binary
actions", arXiv:2601.15478v2, p. 40) on the binary-action instance `I` (agents = actions = `[n]`, `owner = id`)
with objective `φ`: for every `k = 8, …, n` and `j = 0, …, ⌊log₂ n⌋`, `T` is a demand bundle at the prices of
line 6 (any valid demand answer), `U ⊆ T` has `|U| = min(|T|, ⌊k/8⌋)` (line 8), `V` is a demand bundle at the
prices of Lemma 2.6 for `T`, `U`, `γ = 2` (line 9); the output is a pair of the final `C` maximizing `φ`
(line 11). -/
def IsAlg6Run (I : Instance n n) (φ : (Fin n → ℝ) → Finset (Fin n) → ℝ) (tr : Alg6Trace n) : Prop :=
  (∀ k j, 8 ≤ k → k ≤ n → j ≤ Nat.log 2 n →
    IsDemand I.f (alg6Prices I k j) (tr.T k j) ∧ tr.U k j ⊆ tr.T k j ∧
    (tr.U k j).card = min (tr.T k j).card (k / 8) ∧
    IsDemand I.f (alg6PricesV (tr.U k j) I k) (tr.V k j)) ∧
  (tr.outα, tr.outS) ∈ tr.candidates I ∧
  ∀ x ∈ tr.candidates I, φ x.1 x.2 ≤ φ tr.outα tr.outS

end EqualPay


