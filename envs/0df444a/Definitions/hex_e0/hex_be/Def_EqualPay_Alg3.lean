-- Prove2me | Definitions.hex_e0.hex_be.Def_EqualPay_Alg3
-- name    : EqualPay_Alg3
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:13.816439+00:00
-- url     : https://prove2.me/theorems/e0be98f3-78a8-5a79-9c1e-2679674c6918
-- title:
--   Algorithm 3 (two-stage bucketing for XOS price of equality) and its bucket structure
-- statement:
--   A **run of Algorithm 3** on input $(\alpha^\star,S^\star)$: $N=A(S^\star)$, $Z=\{i\in N:\alpha^\star_i>1/2\}$; if some $z\in Z$ has $(1-\alpha^\star_z)f(S^\star_z)\ge4f(S^\star_{-z})$, return $\alpha_z=(\alpha^\star_z+1)/2$ and $0$ elsewhere (line 6). Otherwise order $N\setminus Z$ by non-increasing $\alpha^\star$ (ties arbitrary), let $X=\{i:\alpha^\star_i<1/(2n)\}$, $k=|N\setminus(Z\cup X)|$, and build buckets: from $b_0=0$, while $b_h+1\le k$: $a_h=b_{h-1}+1$, $b_h=\min\{a_h+\lfloor1/(2\alpha^\star_{a_h})\rfloor,k+1\}$, $B_h$ the agents at positions $a_h..b_h-1$ and $B'_h$ the agent at position $b_h$ ($\emptyset$ if $b_h=k+1$). Pick $B\in\arg\max_{Q\in\{X,B_1..B_h,B'_1..B'_h\}}f(S^\star|_Q)$, $p_B=\max_{i\in B}\alpha^\star_i$ ($0$ if $B=\emptyset$) and return $\alpha^{eq}(\tfrac32p_B,B)$ (line 17).
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Algorithm 3 and Figure 2, p. 24

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

namespace EqualPay

variable {n m : ℕ}

/-- The bucket boundaries `(a_h, b_h)` of lines 9–13 of Algorithm 3 (arXiv:2601.15478v2, p. 24), for the
`k` agents of payment `≥ 1/(2n)` at positions `1, …, k` with payments `w 1 ≥ w 2 ≥ …`: starting from `b_0 = 0`,
while `b_h + 1 ≤ k`: `a_h = b_{h−1} + 1`, `b_h = min{a_h + ⌊1/(2 w(a_h))⌋, k + 1}`. The first argument is fuel;
`k + 1` rounds suffice because `b_h ≥ a_h > b_{h−1}`. -/
noncomputable def bucketBounds (k : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, b =>
    if b + 1 ≤ k then
      (b + 1, min (b + 1 + ⌊1 / (2 * w (b + 1))⌋₊) (k + 1)) ::
        bucketBounds k w fuel (min (b + 1 + ⌊1 / (2 * w (b + 1))⌋₊) (k + 1))
    else []

/-- The agents at the (1-based) positions `a, …, b − 1` of the ordering `ord`. -/
def posAgents (ord : List (Fin n)) (a b : ℕ) : Finset (Fin n) := ((ord.drop (a - 1)).take (b - a)).toFinset

/-- `B'_h = {b_h}`, and `∅` if `b_h = k + 1` (line 13). -/
def primeBucket (ord : List (Fin n)) (k b : ℕ) : Finset (Fin n) :=
  if b ≤ k then ((ord.drop (b - 1)).take 1).toFinset else ∅

/-- The payment `α⋆` of the agent at (1-based) position `r` of `ord` (`0` past its end). -/
def posPay (ord : List (Fin n)) (αs : Fin n → ℝ) (r : ℕ) : ℝ := ((ord[r - 1]?).map αs).getD 0

/-- `max_{i ∈ B} α_i` (`0` for `B = ∅`). -/
noncomputable def maxOn (α : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  if h : B.Nonempty then B.sup' h α else 0

/-- The small agents `N \ Z` of line 7 of Algorithm 3: the agents of `A(S⋆)` with `α⋆_i ≤ 1/2`. -/
noncomputable def smallAgents (I : Instance n m) (αs : Fin n → ℝ) (Ss : Finset (Fin m)) : Finset (Fin n) := by
  classical exact (I.agentsOf Ss).filter fun i => ¬ (1 / 2 < αs i)

/-- The bucket structure computed from a set of small agents `N`, ordered by `ord`, (lines 8–14 of Algorithm 3):
`X = {i ∈ N | α⋆_i < 1/(2n)}`, `k = |N \ X|`, the boundaries, and the list of buckets
`[X, B_1, …, B_h, B'_1, …, B'_h]`. -/
noncomputable def bucketsOf (N : Finset (Fin n)) (αs : Fin n → ℝ) (ord : List (Fin n)) :
    List (Finset (Fin n)) := by
  classical exact
    let X := N.filter fun i => αs i < 1 / (2 * (n : ℝ))
    let k := (N \ X).card
    let bds := bucketBounds k (posPay ord αs) (k + 1) 0
    X :: (bds.map fun ab => posAgents ord ab.1 ab.2) ++ (bds.map fun ab => primeBucket ord k ab.2)

/-- The number `h` of middle buckets `B_1, …, B_h` computed from `N` and `ord` (so line 14 has `2h + 1`
buckets). -/
noncomputable def numMiddle (N : Finset (Fin n)) (αs : Fin n → ℝ) (ord : List (Fin n)) : ℕ := by
  classical exact
    let X := N.filter fun i => αs i < 1 / (2 * (n : ℝ))
    let k := (N \ X).card
    (bucketBounds k (posPay ord αs) (k + 1) 0).length

/-- `ord` lists the agents of `N` once each in non-increasing order of `α⋆` ("rename remaining agents so that
`α⋆_1 ≥ α⋆_2 ≥ …`", ties arbitrary). -/
def IsSortedOrder (N : Finset (Fin n)) (αs : Fin n → ℝ) (ord : List (Fin n)) : Prop :=
  ord.Nodup ∧ ord.toFinset = N ∧ ord.Pairwise fun i j => αs j ≤ αs i

/-- The internal choices of a run of Algorithm 3: the large agent `z` if it returns in line 6, the ordering of
line 7, and the bucket `B` of line 15; and its output. -/
structure Alg3Trace (n : ℕ) where
  /-- `some z` if the run returns in line 6, `none` if it returns in line 17. -/
  large : Option (Fin n)
  /-- The ordering of the small agents (line 7). -/
  ord : List (Fin n)
  /-- The bucket `B` of line 15. -/
  B : Finset (Fin n)
  /-- The returned contract. -/
  out : Fin n → ℝ

/-- `tr` is a run of **Algorithm 3** ("An `O(log n/log log n)`-approximation to profit via an equal-pay contract for
XOS `f`", arXiv:2601.15478v2, p. 24) on the instance `I` with input `(α⋆, S⋆)`:
`N = A(S⋆)`, `Z = {i ∈ N | α⋆_i > 1/2}`; if some `z ∈ Z` has `(1 − α⋆_z) f(S⋆_z) ≥ 4 f(S⋆_{−z})`, return
`α_z = (α⋆_z + 1)/2`, `α_i = 0` for `i ≠ z` (lines 3–6). Otherwise order `N \ Z` by non-increasing `α⋆` (line 7),
form the buckets of lines 8–14, pick `B ∈ argmax_{Q ∈ 𝓑} f(S⋆|_Q)` (line 15), `p_B = max_{i ∈ B} α⋆_i` (line 16)
and return `α^eq((3/2) p_B, B)` (line 17). Ties are arbitrary. -/
def IsAlg3Run (I : Instance n m) (αs : Fin n → ℝ) (Ss : Finset (Fin m)) (tr : Alg3Trace n) : Prop :=
  match tr.large with
  | some z => z ∈ I.agentsOf Ss ∧ 1 / 2 < αs z ∧
      4 * I.f (I.rest Ss z) ≤ (1 - αs z) * I.f (I.part Ss z) ∧
      tr.out = fun i => if i = z then (αs z + 1) / 2 else 0
  | none => (∀ z ∈ I.agentsOf Ss, 1 / 2 < αs z → (1 - αs z) * I.f (I.part Ss z) < 4 * I.f (I.rest Ss z)) ∧
      IsSortedOrder (smallAgents I αs Ss) αs tr.ord ∧
      tr.B ∈ bucketsOf (smallAgents I αs Ss) αs tr.ord ∧
      (∀ Q ∈ bucketsOf (smallAgents I αs Ss) αs tr.ord,
        I.f (I.restrictAgents Ss Q) ≤ I.f (I.restrictAgents Ss tr.B)) ∧
      tr.out = alphaEq ((3 / 2) * maxOn αs tr.B) tr.B

end EqualPay


