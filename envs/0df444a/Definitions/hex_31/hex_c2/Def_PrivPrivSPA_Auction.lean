-- Prove2me | Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
-- name    : PrivPrivSPA_Auction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:40.177491+00:00
-- url     : https://prove2.me/theorems/31c288e2-de0a-5199-8508-a5adc3873cf6
-- title:
--   Second-price auction primitives: max, min, second-highest entry, uniform tie-breaking
-- statement:
--   For a profile $x\in\mathbb R^N$ (bids, values or real signals; bidders $\mathrm{Fin}\,N$):
--
--   1. $\max(x)=\max_i x_i$ and $\min(x)=\min_i x_i$.
--   2. $\mathrm{secmax}(x)=\min_i\max_{j\ne i}x_j$, the second-highest entry counted with multiplicity (it equals $\max(x)$ when the top is tied).
--   3. $m(x)$, the number of coordinates attaining $\max(x)$ (p. 17).
--   4. Uniform tie-breaking (p. 8): $\omega_i(b)=1/|\arg\max_j b_j|$ if $i\in\arg\max_j b_j$, else $0$.
--
--   **Formalization Note** $\max$/$\min$ are real $\sup$/$\inf$ over the finite index set; for $N\ge1$ they are attained (every result assumes $N\ge2$).
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Section 2, p. 8; Section 3.2, p. 17

import Mathlib

/-!
# Second-price auction primitives: max, min, second-highest entry, uniform tie-breaking

Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*,
arXiv:2604.24530v2, Section 2 (p. 8) and Section 3.2 (p. 17).

**Formalization Note.**
* Bidders are `Fin N`; a profile (of bids, values or real signals) is `x : Fin N → ℝ`.
* `maxv x = max_i x_i` and `minv x = min_i x_i` are the real `⨆`/`⨅` over the finite index type
  `Fin N`; for `N ≥ 1` they are the attained maximum/minimum (at `N = 0` they are the junk
  value `0`; every result of the mission assumes `N ≥ 2`).
* `secmax x` (the paper's `secmax`) is the second-highest entry counted with multiplicity:
  `secmax x = min_i max_{j ≠ i} x_j`. Removing a top entry leaves the second-highest entry and
  removing any other entry leaves the maximum, so for `N ≥ 2` this is the second-highest entry;
  when the top is tied it equals the maximum (the price of a tied second-price auction).
* `numMax x` is the paper's `m(x)` (p. 17), the number of coordinates attaining `max(x)`.
* `alloc b i` is the paper's `ω_i(b)` (p. 8): `1/|argmax_j b_j|` if `i ∈ argmax_j b_j`,
  else `0` (uniform tie-breaking).
-/

namespace PrivPrivSPA

/-- `max(x) = max_i x_i` (as a real `⨆` over the finite index set). -/
noncomputable def maxv {N : ℕ} (x : Fin N → ℝ) : ℝ := ⨆ i, x i

/-- `min(x) = min_i x_i` (as a real `⨅` over the finite index set). -/
noncomputable def minv {N : ℕ} (x : Fin N → ℝ) : ℝ := ⨅ i, x i

/-- `secmax(x)`: the second-highest entry with multiplicity, `min_i max_{j ≠ i} x_j`. -/
noncomputable def secmax {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ⨅ i, ⨆ j : {j : Fin N // j ≠ i}, x j

open Classical in
/-- `m(x)` (p. 17): the number of coordinates attaining the maximum of `x`. -/
noncomputable def numMax {N : ℕ} (x : Fin N → ℝ) : ℕ :=
  (Finset.univ.filter (fun i => x i = maxv x)).card

open Classical in
/-- `ω_i(b)` (p. 8): uniform tie-breaking among the highest bids. -/
noncomputable def alloc {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  if b i = maxv b then ((numMax b : ℕ) : ℝ)⁻¹ else 0

end PrivPrivSPA


