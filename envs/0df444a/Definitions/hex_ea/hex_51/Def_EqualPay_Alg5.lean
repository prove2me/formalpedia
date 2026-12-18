-- Prove2me | Definitions.hex_ea.hex_51.Def_EqualPay_Alg5
-- name    : EqualPay_Alg5
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:23.580348+00:00
-- url     : https://prove2.me/theorems/ea51c905-252a-5f87-8473-97be80407e88
-- title:
--   Algorithm 5 (GS, BEST objectives) with the repairs of Proposition B.11, and the Lemma 2.6 demand prices
-- statement:
--   The **share prices** of a share vector $\alpha$ are $c_j/\alpha_i$ for $j\in T_i$, with $0/0=0$ and $c/0=\infty$ for $c>0$ ($\infty$ represented by the price $2$: with $0\le f\le1$ monotone, no demand bundle contains such an action). A **run of Algorithm 5** on $(\varphi,\alpha^\star,S^\star)$: if some agent $i$ has $\alpha^\star_i>1/2$, $\alpha^\dagger=\alpha^\star|_i$ and $S^\dagger\subseteq T_i$ maximizes $f(S'_i)-\sum_{j\in S'_i}c_j/\alpha^\star_i$ **and contains $S^\star_i$** (repair); the remaining agents of $A(S^\star)$ with $\alpha^\star\le1/2$ are ordered and bucketed **as in Algorithm 3** (repair), $B\in\arg\max f(S^\star|_Q)$, $\alpha'=\alpha^{eq}(\frac32p_B,B)$, $S'$ a demand bundle at the share prices of $\alpha'$; the output is the better of $(\alpha',S')$ and $(\alpha^\dagger,S^\dagger)$ under $\varphi$ ($(\alpha',S')$ if there is no such $i$).
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Algorithm 5, p. 37; proof of Proposition B.11, p. 36

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

variable {n m : ℕ}

/-- The demand prices `c_j/α_i` (`j ∈ T_i`) of Lemma 2.6 and Algorithms 5 and 6, with `0/0 = 0`, and `c/0 = ∞` for
`c > 0` represented by the price `2`.

**Formalization Note** With `0 ≤ f ≤ 1` and `f` monotone, adding an action of price `2` lowers `f(S) − p(S)` by
more than `1`, so no demand bundle contains it: the demand set at these prices is the demand set at the infinite
prices of the paper. -/
noncomputable def sharePrices (I : Instance n m) (α : Fin n → ℝ) : Fin m → ℝ := fun j =>
  if α (I.owner j) = 0 then (if I.c j = 0 then 0 else 2) else I.c j / α (I.owner j)

/-- The internal choices of a run of Algorithm 5 and its output pair. -/
structure Alg5Trace (n m : ℕ) where
  /-- `some i` if line 2 finds an agent with `α⋆_i > 1/2`. -/
  large : Option (Fin n)
  /-- `S†` of line 4. -/
  Sdag : Finset (Fin m)
  /-- The ordering of line 6. -/
  ord : List (Fin n)
  /-- The bucket `B` of line 15. -/
  B : Finset (Fin n)
  /-- `S'` of line 18. -/
  Sprime : Finset (Fin m)
  /-- The returned contract. -/
  outα : Fin n → ℝ
  /-- The returned profile. -/
  outS : Finset (Fin m)

/-- `α'` of line 17 of Algorithm 5: `(3/2) p_B` on the bucket `B`, `0` elsewhere. -/
noncomputable def Alg5Trace.αprime (tr : Alg5Trace n m) (αs : Fin n → ℝ) : Fin n → ℝ :=
  alphaEq ((3 / 2) * maxOn αs tr.B) tr.B

/-- `tr` is a run of **Algorithm 5** ("An `O(log n/log log n)`-approximation to any BEST objective via an equal-pay
contract for GS `f`", arXiv:2601.15478v2, p. 37), with the repairs declared in Proposition B.11, on `I`, the
objective `φ` and the input `(α⋆, S⋆)`:
* lines 1–5: `N = A(S⋆)`; if some `i` has `α⋆_i > 1/2`, then `α† = α⋆|_i`, `S† ⊆ T_i` maximizes
  `f(S'_i) − Σ_{j ∈ S'_i} c_j/α⋆_i` over `S'_i ⊆ T_i` **and contains `S⋆_i`** (repair), and `N ← N \ {i}`;
* lines 6–16: the small agents of `N` ordered by non-increasing `α⋆` and bucketed **as in Algorithm 3's loop**
  (repair: the printed loop `while a_h < k` skips agent `k`), `B ∈ argmax_{Q} f(S⋆|_Q)`, `p_B = max_{i ∈ B} α⋆_i`;
* lines 17–18: `α' = α^eq((3/2) p_B, B)` and `S'` a demand bundle at the prices `c_j/α'_i` (`0/0 = 0`,
  `c/0 = ∞`);
* lines 19–23: return the better of `(α', S')` and `(α†, S†)` under `φ` (`(α', S')` if line 2 found no agent).
The small agents are `N` minus every agent with `α⋆ > 1/2` (with `Σ α⋆ < 1` there is at most one). -/
def IsAlg5Run (I : Instance n m) (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) (αs : Fin n → ℝ)
    (Ss : Finset (Fin m)) (tr : Alg5Trace n m) : Prop :=
  (match tr.large with
    | some i => 1 / 2 < αs i ∧ tr.Sdag ⊆ I.actions i ∧
        (∀ D ⊆ I.actions i, I.f D - I.cost D / αs i ≤ I.f tr.Sdag - I.cost tr.Sdag / αs i) ∧
        I.part Ss i ⊆ tr.Sdag
    | none => ∀ i, αs i ≤ 1 / 2) ∧
  IsSortedOrder (smallAgents I αs Ss) αs tr.ord ∧
  tr.B ∈ bucketsOf (smallAgents I αs Ss) αs tr.ord ∧
  (∀ Q ∈ bucketsOf (smallAgents I αs Ss) αs tr.ord,
    I.f (I.restrictAgents Ss Q) ≤ I.f (I.restrictAgents Ss tr.B)) ∧
  IsDemand I.f (sharePrices I (tr.αprime αs)) tr.Sprime ∧
  (match tr.large with
    | none => tr.outα = tr.αprime αs ∧ tr.outS = tr.Sprime
    | some i =>
      if φ (restrictContract αs {i}) tr.Sdag ≤ φ (tr.αprime αs) tr.Sprime then
        tr.outα = tr.αprime αs ∧ tr.outS = tr.Sprime
      else tr.outα = restrictContract αs {i} ∧ tr.outS = tr.Sdag)

end EqualPay


