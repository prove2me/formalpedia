-- Prove2me | Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
-- name    : AutobidShopping_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:55:00.923248+00:00
-- url     : https://prove2.me/theorems/3dd2ce44-48e8-504c-8aec-00bb8c70c647
-- title:
--   Position auction with multi-item bidders: rankings, validity, values, welfare, tie-breaking rules
-- statement:
--   The sponsored-shopping position auction of Section 2 (pp. 5–6).
--
--   1. **Instance.** $n$ bidders, each with $m$ items (ads) $(i,j)$, and $K$ slots. Values $v_{ij}\ge 0$ with $v_{i1}\ge\dots\ge v_{im}$; click-through rates $c_1\ge\dots\ge c_K$ with $0\le c_k\le1$. The click-through rate of a rank $k>K$ is $0$ (no slot), which is also the convention $c_{K+1}=0$.
--   2. **Rankings.** $\Omega$ is the set of all permutations of the $nm$ items; $a(k)$ is the item at rank $k$. A ranking $a$ is *valid* under bids $b$ if $b_{a(1)}\ge b_{a(2)}\ge\dots\ge b_{a(nm)}$ (ties allowed).
--   3. **Values and welfare.** $V_i(a)=\sum_{k\le K,\ a(k)=(i,j)}c_k v_{ij}$, $\mathrm{Wel}(a)=\sum_i V_i(a)$, $\mathrm{Wel}_{\mathrm{opt}}=\max_{a\in\Omega}\mathrm{Wel}(a)$.
--   4. **Tie-breaking rules.** A tie-breaking rule is a probability distribution $\pi$ on $\Omega$; it is valid under $b$ if every ranking in its support is; $\mathbb E_{a\sim\pi}[f(a)]=\sum_a\pi(a)f(a)$; the point mass at a ranking is the deterministic rule.
--   5. **Uniform bids** (Section 2.4): $b_{ij}=\alpha_i v_{ij}$.
--
--   **Formalization Note** Indices are 0-based (`Fin n`, `Fin m`, ranks `Fin (n*m)`); rankings are equivalences `Fin (n*m) ≃ Fin n × Fin m`. The standing assumptions are the predicate `IsInstance`; $0\le c_k\le 1$ for all $k$ is, under monotonicity, $c_1\le1$ (the paper's WLOG) and $c_K\ge0$ (rates are nonnegative). Ranks beyond $K$ get click-through rate $0$, which covers $K>nm$.
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Section 2, pp. 5–6, and Section 2.4, p. 8

import Mathlib

namespace AutobidShopping

/-!
# The sponsored-shopping position auction: items, rankings, values, welfare, tie-breaking rules

Dütting, Li, Paes Leme, Spendlove and Teng, *Autobidding Equilibria in Sponsored Shopping*,
arXiv:2602.21966v2, Section 2 (pp. 5–6) and the uniform bids of Section 2.4 (p. 8).

**Formalization Note.**
* Bidders are `Fin n`, each bidder has `m` items (ads) indexed by `Fin m`; the item `(i, j)`
  is bidder `i`'s `j`-th item and the set of all `nm` items is `Item n m = Fin n × Fin m`.
  Indices are 0-based: the paper's bidder `i`, item `j`, rank `k` are `i - 1`, `j - 1`, `k - 1`.
* Values are a function `v : Item n m → ℝ`; click-through rates `c_1, …, c_K` are a function
  `c : Fin K → ℝ` (`c ⟨k - 1, _⟩ = c_k`).
* `Alloc n m = Fin (n * m) ≃ Item n m` is the set `Ω` of all permutations (rankings) of the
  `nm` items: `a t` is the item at (0-based) rank `t`, i.e. the paper's `a(t + 1)`.
* `ctr c t` is the click-through rate of 0-based rank `t`: `c_{t+1}` when `t < K` and `0`
  otherwise. Ranks beyond `K` receive no slot. This covers `K > nm` (the paper implicitly has
  `K ≤ nm`) and encodes the paper's convention `c_{K+1} = 0` (p. 13).
* `IsInstance v c` collects the standing assumptions of p. 5: `v_ij ≥ 0`, `v_i1 ≥ ⋯ ≥ v_im`,
  `c_1 ≥ ⋯ ≥ c_K`, `c_1 ≤ 1`, and `c_K ≥ 0` (rates are nonnegative; Lemma 2's layered sums use
  `c_k − c_{k+1} ≥ 0` with `c_{K+1} = 0`). Given monotonicity, `0 ≤ c_k ≤ 1` for every `k` is
  equivalent to `c_K ≥ 0` and `c_1 ≤ 1`.
* Validity is weak (ties allowed): `b_{a(1)} ≥ ⋯ ≥ b_{a(nm)}`.
* `bidderValue v c a i = V_i(a) = Σ_{k ≤ K, a(k) = (i,j)} c_k v_ij`, `welfare = Σ_i V_i`,
  `optWelfare = max_{a ∈ Ω} Wel(a)` (a maximum over the finite nonempty set `Ω`).
* A tie-breaking rule `π` is a function `Ω → ℝ` with `IsDistribution π`: nonnegative weights
  summing to `1` (a genuine probability distribution on the finite set `Ω`); its support is
  `{a | π a ≠ 0}`; `expect π f = E_{a∼π}[f(a)] = Σ_a π(a) f(a)`.
* `uniformBids α v` is the uniform bid profile `b_ij = α_i v_ij` of Section 2.4.
-/

open Finset

/-- The items: `(i, j)` is bidder `i`'s `j`-th item (ad). -/
abbrev Item (n m : ℕ) := Fin n × Fin m

/-- The set `Ω` of all rankings (permutations) of the `nm` items: `a t` is the item at
0-based rank `t`. -/
abbrev Alloc (n m : ℕ) := Fin (n * m) ≃ Item n m

/-- The canonical ranking `(0,0), (0,1), …, (0,m-1), (1,0), …` (row-major order). -/
def canonAlloc (n m : ℕ) : Alloc n m := finProdFinEquiv.symm

instance (n m : ℕ) : Nonempty (Alloc n m) := ⟨canonAlloc n m⟩

/-- Click-through rate of 0-based rank `t`: `c_{t+1}` if `t < K`, and `0` beyond the `K` slots. -/
def ctr {K : ℕ} (c : Fin K → ℝ) (t : ℕ) : ℝ := if h : t < K then c ⟨t, h⟩ else 0

/-- Standing assumptions of Section 2 (p. 5): nonnegative values, non-increasing in `j` for
each bidder; click-through rates non-increasing with `0 ≤ c_k ≤ 1`. -/
def IsInstance {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) : Prop :=
  (∀ x, 0 ≤ v x) ∧ (∀ i : Fin n, Antitone fun j : Fin m => v (i, j)) ∧ Antitone c ∧
    ∀ k, 0 ≤ c k ∧ c k ≤ 1

/-- An allocation `a ∈ Ω` is valid under bids `b` if items are ranked non-increasingly by bid:
`b_{a(1)} ≥ b_{a(2)} ≥ ⋯ ≥ b_{a(nm)}` (p. 5). -/
def IsValid {n m : ℕ} (b : Item n m → ℝ) (a : Alloc n m) : Prop :=
  ∀ s t : Fin (n * m), s ≤ t → b (a t) ≤ b (a s)

/-- The value of bidder `i` under `a`: `V_i(a) = Σ_{k ∈ [K] : a(k) = (i,j)} c_k v_ij` (p. 5). -/
def bidderValue {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) (i : Fin n) : ℝ :=
  ∑ t : Fin (n * m), if (a t).1 = i then ctr c t * v (a t) else 0

/-- Social welfare `Wel(a) = Σ_i V_i(a)` (p. 5). -/
def welfare {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) : ℝ :=
  ∑ i, bidderValue v c a i

/-- Optimal social welfare `Wel_opt = max_{a ∈ Ω} Wel(a)` with respect to the true values (p. 6). -/
noncomputable def optWelfare {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (welfare v c)

/-- `π` is a probability distribution over `Ω`: nonnegative weights summing to `1` (p. 6). -/
def IsDistribution {n m : ℕ} (π : Alloc n m → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1

/-- `π` is valid under `b`: every allocation in its support is valid under `b` (p. 6). -/
def IsValidDist {n m : ℕ} (b : Item n m → ℝ) (π : Alloc n m → ℝ) : Prop :=
  ∀ a, π a ≠ 0 → IsValid b a

/-- Expectation `E_{a∼π}[f(a)] = Σ_a π(a) f(a)` under a tie-breaking rule `π` (p. 6). -/
def expect {n m : ℕ} (π : Alloc n m → ℝ) (f : Alloc n m → ℝ) : ℝ :=
  ∑ a, π a * f a

/-- The point mass at the allocation `a₀`. -/
noncomputable def pointMass {n m : ℕ} (a₀ : Alloc n m) : Alloc n m → ℝ := by
  classical
  exact fun a => if a = a₀ then 1 else 0

/-- Uniform bidding (Section 2.4, p. 8): bidder `i` bids `b_ij = α_i v_ij` on every item. -/
def uniformBids {n m : ℕ} (α : Fin n → ℝ) (v : Item n m → ℝ) : Item n m → ℝ :=
  fun x => α x.1 * v x

end AutobidShopping


