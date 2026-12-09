-- Prove2me | Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
-- name    : Chemla2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:55:42.384364+00:00
-- url     : https://prove2.me/theorems/b5cff81d-a2f4-56fd-b811-378274b37422
-- title:
--   Definitions: first-price auctions on a bid grid, swap regret, floor deviations, revenue shortfall, frontiers
-- statement:
--   Bid profiles on the grid {0, eta, ..., c_i eta} with values c_i eta; uniform tie-breaking among the highest bids; first-price payoffs; joint bid distributions; the swap-regret gap of a bidder (largest expected gain over all swap maps of its own bid); floor deviations x -> max(x, r) and their gap; the revenue shortfall E[(M - highest bid)_+] at the second-highest value M; the function h_M(u) = M - ((sqrt M - sqrt u)_+)^2; the grid frontier F_eta(eps) (largest shortfall of a two-bidder grid distribution whose swap gaps are at most eps); the integrals I_j = int_0^1 t^(j-1)/(1+t) dt, the cutoffs a_m = eta/(2 I_m) and the construction's tail law; and the continuous-bid analogues (measures on [0, v_i], swap gaps over measurable swap maps, the continuous frontier F_0).
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Section 2

import Mathlib

/-!
# Definitions for Chemla (2026), *A Square-Root Revenue Shortfall in First-Price Auctions*

Source: Matthias Chemla, arXiv:2612.11418v1 (2026), Section 2.

A single object is sold by a first-price auction to `N` bidders with fixed values. The highest bid
`H` wins and pays its bid; ties are broken uniformly. `M` is the second-highest value.

**Discrete (grid) model.** Bids are multiples of a step `η > 0`. Bidder `i` has value `v_i = c_i η`
and bids `b_i η` with an index `b_i ∈ {0, …, c_i}`, so a bid profile is
`b : (i : Fin N) → Fin (c i + 1)`. A joint distribution of recommendations is a nonnegative
weight function on profiles summing to one. A swap rule `φ` for bidder `i` replaces each
recommended bid index by another one; the swap gap `s_i` is the supremum over all swap rules of the
expected payoff gain (equation (1) of the paper). A floor rule with floor `r` raises every bid below
`r` to `r`; the floor gap `e_i` is the supremum over floors `r ≤ M` of the gain.

**Continuous model.** Bids are reals in `[0, v_i]`, the joint distribution is a probability measure on
`Fin N → ℝ` concentrated on the box `∏ [0, v_i]`, and swap rules are measurable maps into `[0, v_i]`.
-/

namespace Chemla2026

open MeasureTheory

/-! ## Discrete model -/

/-- A grid bid profile: bidder `i` bids the index `b i ∈ {0, …, c i}` (the bid is `b i * η`). -/
abbrev Profile {N : ℕ} (c : Fin N → ℕ) := (i : Fin N) → Fin (c i + 1)

/-- The highest bid index `max_i b_i` (the highest bid is this times `η`). -/
def topIdx {N : ℕ} {c : Fin N → ℕ} (b : Profile c) : ℕ :=
  Finset.univ.sup fun i => (b i : ℕ)

/-- The probability `κ_i(b)` that bidder `i` wins at the profile `b`: uniform among the highest
bidders. -/
noncomputable def winProb {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) : ℝ :=
  if (b i : ℕ) = topIdx b then
    1 / ((Finset.univ.filter fun j => (b j : ℕ) = topIdx b).card : ℝ)
  else 0

/-- Expected payoff `u_i(b) = (v_i - b_i) κ_i(b)` on the grid of step `η`. -/
noncomputable def payoff {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (b : Profile c) (i : Fin N) : ℝ :=
  (((c i : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) * η * winProb b i

/-- `μ` is a joint distribution of bid recommendations. -/
def IsDist {N : ℕ} {c : Fin N → ℕ} (μ : Profile c → ℝ) : Prop :=
  (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b = 1

/-- Expected gain of bidder `i` from the swap rule `φ`:
`E_μ[u_i(φ(b_i), b_{-i}) - u_i(b)]`. -/
noncomputable def swapGain {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (μ : Profile c → ℝ) (i : Fin N)
    (φ : Fin (c i + 1) → Fin (c i + 1)) : ℝ :=
  ∑ b, μ b * (payoff η (Function.update b i (φ (b i))) i - payoff η b i)

/-- The full swap gap `s_i = sup_φ E_μ[u_i(φ(b_i), b_{-i}) - u_i(b)]` (equation (1)). -/
noncomputable def swapGap {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (μ : Profile c → ℝ) (i : Fin N) : ℝ :=
  ⨆ φ : Fin (c i + 1) → Fin (c i + 1), swapGain η μ i φ

/-- The floor rule with floor index `r` (capped at `k`): a bid index below `r` is raised to `r`. -/
def floorMap (k r : ℕ) : Fin (k + 1) → Fin (k + 1) :=
  fun x => ⟨max (x : ℕ) (min r k), by omega⟩

/-- The floor gap `e_i`: the supremum of the gain over floors `r ∈ {0, η, …, m η}` with
`m η = M`. -/
noncomputable def floorGap {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (μ : Profile c → ℝ) (i : Fin N)
    (m : ℕ) : ℝ :=
  ⨆ r : Fin (m + 1), swapGain η μ i (floorMap (c i) r)

/-- The expected revenue shortfall `D = E_μ[(M - H)_+]` with `M = m η` and `H = η max_i b_i`. -/
noncomputable def shortfall {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (μ : Profile c → ℝ) (m : ℕ) : ℝ :=
  ∑ b, μ b * max ((m : ℝ) * η - (topIdx b : ℝ) * η) 0

/-- The function `h_M(u) = M - (√M - √u)_+²`, equal to `2√(Mu) - u` for `u ≤ M` and to `M`
for `u ≥ M`. -/
noncomputable def hM (M u : ℝ) : ℝ := M - (max (Real.sqrt M - Real.sqrt u) 0) ^ 2

/-- The grid frontier `F_η(ε)` for two bidders of value `M = J η`: the supremum of the shortfall
over joint grid distributions with `s_1, s_2 ≤ ε`. -/
noncomputable def gridFrontier (J : ℕ) (η ε : ℝ) : ℝ :=
  sSup {D : ℝ | ∃ μ : Profile (fun _ : Fin 2 => J) → ℝ, IsDist μ ∧ swapGap η μ 0 ≤ ε ∧
    swapGap η μ 1 ≤ ε ∧ D = shortfall η μ J}

/-- The integrals `I_j = ∫₀¹ t^{j-1} / (1 + t) dt` used in the grid construction. -/
noncomputable def I (j : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ (j - 1) / (1 + t)

/-- The cutoffs `a_m = η / (2 I_m)`. -/
noncomputable def cutoff (η : ℝ) (m : ℕ) : ℝ := η / (2 * I m)

/-- Tail of the price distribution used in the proof of Theorem 2.2(B): with price index `j`
(bid `M - jη`), `S_j = 1` for `j ≤ m`, `S_j = I_j / I_m` for `m < j ≤ J`, and `S_j = 0` for
`j > J`. -/
noncomputable def tail (J m j : ℕ) : ℝ :=
  if j ≤ m then 1 else if J < j then 0 else I j / I m

/-- Cumulative bid law of that construction: `lawC J m x` is the probability of a bid index
strictly below `x`, i.e. of a price index above `J - x`. The bid index `x` has probability
`lawC J m (x + 1) - lawC J m x`. -/
noncomputable def lawC (J m : ℕ) (x : ℕ) : ℝ := tail J m (J + 1 - x)

/-! ## Continuous model -/

/-- The probability that bidder `i` wins at the real bid profile `b` (uniform tie-breaking). -/
noncomputable def contWinProb {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  if b i = ⨆ j, b j then
    1 / ((Finset.univ.filter fun j => b j = ⨆ k, b k).card : ℝ)
  else 0

/-- Expected payoff `u_i(b) = (v_i - b_i) κ_i(b)` with continuous bids. -/
noncomputable def contPayoff {N : ℕ} (v : Fin N → ℝ) (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  (v i - b i) * contWinProb b i

/-- `μ` is a joint distribution of continuous bids concentrated on `∏ [0, v_i]`. -/
def IsContDist {N : ℕ} (v : Fin N → ℝ) (μ : Measure (Fin N → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ b ∂μ, ∀ i, b i ∈ Set.Icc 0 (v i)

/-- The continuous swap gap: the supremum over measurable swap rules `φ` with values in `[0, v_i]`
of `E_μ[u_i(φ(b_i), b_{-i}) - u_i(b)]`. -/
noncomputable def contSwapGap {N : ℕ} (v : Fin N → ℝ) (μ : Measure (Fin N → ℝ)) (i : Fin N) : ℝ :=
  ⨆ φ : {φ : ℝ → ℝ // Measurable φ ∧ ∀ x, φ x ∈ Set.Icc 0 (v i)},
    ∫ b, (contPayoff v (Function.update b i (φ.1 (b i))) i - contPayoff v b i) ∂μ

/-- The continuous floor gap: the supremum over floors `r ∈ [0, M]` of the gain from bidding
`max(b_i, r)`. -/
noncomputable def contFloorGap {N : ℕ} (v : Fin N → ℝ) (μ : Measure (Fin N → ℝ)) (i : Fin N)
    (M : ℝ) : ℝ :=
  ⨆ r : Set.Icc (0 : ℝ) M,
    ∫ b, (contPayoff v (Function.update b i (max (b i) r.1)) i - contPayoff v b i) ∂μ

/-- The continuous shortfall `D = E_μ[(M - H)_+]` with `H = max_i b_i`. -/
noncomputable def contShortfall {N : ℕ} (μ : Measure (Fin N → ℝ)) (M : ℝ) : ℝ :=
  ∫ b, max (M - ⨆ i, b i) 0 ∂μ

/-- The continuous frontier `F_0(ε)` for two bidders of value `M`. -/
noncomputable def contFrontier (M ε : ℝ) : ℝ :=
  sSup {D : ℝ | ∃ μ : Measure (Fin 2 → ℝ), IsContDist (fun _ => M) μ ∧
    contSwapGap (fun _ => M) μ 0 ≤ ε ∧ contSwapGap (fun _ => M) μ 1 ≤ ε ∧ D = contShortfall μ M}

end Chemla2026


