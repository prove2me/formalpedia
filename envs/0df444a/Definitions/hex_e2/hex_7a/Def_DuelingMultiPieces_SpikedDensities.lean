-- Prove2me | Definitions.hex_e2.hex_7a.Def_DuelingMultiPieces_SpikedDensities
-- name    : DuelingMultiPieces_SpikedDensities
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:40:10.64748+00:00
-- url     : https://prove2.me/theorems/e27ad642-b9b6-5eba-ab36-729cec7daccd
-- title:
--   Spiked densities σ^k_0, σ^k_{w;z} (Definition 2) and distinguishing partitions (Definition 3)
-- statement:
--   For $k\ge2$ the cake is split into $k+1$ consecutive intervals alternating high, low, high, … (starting high): $n_H=\lfloor k/2\rfloor+1$ high intervals of length $\ell_k=1/(3(\lfloor k/2\rfloor+1/2))$ and $n_L=\lceil k/2\rceil$ low intervals sharing the remaining length equally; $H^k$, $L^k$ are their unions.
--
--   - $\sigma^k_0=3/2$ on $H^k$ and $(1-\tfrac32\mu(H^k))/\mu(L^k)$ on $L^k$ (eq. (101)).
--   - $\sigma^k_{w;z}(x)=2$ if $x/\ell_k\in(z-w,z]$, $=1$ if $x/\ell_k\in(z,z+w)$, $=\sigma^k_0(x)$ otherwise (eq. (102)), used for $z\in[5/6,11/12]$, $w\in(0,1/48]$.
--   - A cut vector **distinguishes** $z$ (Definition 3) via bin $j$ if a Bob with density $\sigma^k_{w;z}$ weakly prefers bin $j$, a Bob with density $\sigma^k_0$ weakly prefers the other bin, and the two Bobs are not both indifferent (at least one preference is strict).
--
--   **Formalization Note** Intervals are half-open; their endpoints are a null set. Definition 3 ("prefer different pieces") is read as opposite weak preferences that are not both indifference; this contains the strict reading. Two Bobs that are both indifferent do not prefer different pieces, and counting such partitions would make Lemma 13 false (for $k=2$, cuts $(0.15,\,0.15+2/3)$, $z=11/12$, $w=1/48$: both Bobs value each bin at $1/2$ and bin $1$ has length $2/3$). The proof of Lemma 13 uses $V^{\sigma_0}(B)\le1/2\le V^{\sigma_{w;z}}(B)$ and a cut point in the spike, which needs $V^{\sigma_0}(B)\ne V^{\sigma_{w;z}}(B)$.
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Definition 2 (p. 43) and Definition 3 (p. 48)

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model

namespace DuelingMultiPieces

/-!
# Spiked value densities (Definition 2) and distinguishing partitions (Definition 3)

Brânzei and Phillips, *Dueling over Multiple Pieces of Dessert*, arXiv:2602.11486v1,
Definition 2 (p. 43) and Definition 3 (p. 48).

**Formalization Note.**
* For `k ≥ 2` the cake is split into `k + 1` consecutive intervals `I_0, …, I_k` alternating high,
  low, high, … (starting high). The `n_H = ⌊k/2⌋ + 1` high intervals have length
  `ℓ_k = 1/(3(⌊k/2⌋ + 1/2))`; the `n_L = ⌈k/2⌉` low intervals share the remaining length
  `1 − n_H ℓ_k` equally (`lowLen k`). Interval `I_i` starts at
  `⌈i/2⌉ ℓ_k + ⌊i/2⌋ lowLen k` and is taken half-open; endpoints are a null set.
* `sigma0 k` is `σ^k_0` (eq. (101)): `3/2` on `H^k`, and `(1 − (3/2) μ(H^k))/μ(L^k)` elsewhere,
  with `μ(H^k) = n_H ℓ_k`, `μ(L^k) = 1 − n_H ℓ_k`. Outside `[0,1]` its value is irrelevant.
* `sigmaSpike k w z` is `σ^k_{w;z}` (eq. (102)): `2` where `x/ℓ_k ∈ (z − w, z]`, `1` where
  `x/ℓ_k ∈ (z, z + w)`, `σ^k_0` elsewhere; the paper uses it for `z ∈ [5/6, 11/12]`,
  `w ∈ (0, 1/48]`.
* Definition 3 ("a Bob with value density `σ^k_0` and a Bob with value density `σ^k_{w;z}` prefer
  different pieces"): `Distinguishes k w z x j` says that `σ^k_{w;z}` weakly prefers bin `j`,
  `σ^k_0` weakly prefers the other bin, and at least one of the two preferences is strict (the two
  Bobs are not both indifferent). This contains the strict reading (both preferences strict). A
  partition on which both Bobs are indifferent does not "prefer different pieces", and must be
  excluded: for `k = 2` the cuts `x = (0.15, 0.15 + 2/3)` with `z = 11/12`, `w = 1/48` give both
  Bobs value `1/2` for each bin (the spike lies inside bin `1`), and bin `1` has length `2/3`, so
  Lemma 13 would fail. The proof of Lemma 13 (p. 48) uses `V^{σ_0}(B) ≤ 1/2 ≤ V^{σ_{w;z}}(B)` for
  the `σ_{w;z}`-preferred piece `B` and that a distinguishing partition cuts the spike, which needs
  `V^{σ_0}(B) ≠ V^{σ_{w;z}}(B)`.
-/

open MeasureTheory Set

/-- Length `ℓ_k = 1/(3(⌊k/2⌋ + 1/2))` of each high-value interval. -/
noncomputable def highLen (k : ℕ) : ℝ := 1 / (3 * (((k / 2 : ℕ) : ℝ) + 1 / 2))

/-- Number of high-value intervals `n_H = ⌊k/2⌋ + 1`. -/
def numHigh (k : ℕ) : ℕ := k / 2 + 1

/-- Number of low-value intervals `n_L = ⌈k/2⌉`. -/
def numLow (k : ℕ) : ℕ := (k + 1) / 2

/-- Length of each low-value interval: `(1 − n_H ℓ_k)/n_L`. -/
noncomputable def lowLen (k : ℕ) : ℝ := (1 - (numHigh k : ℝ) * highLen k) / (numLow k : ℝ)

/-- Left endpoint of the interval `I_i`: `⌈i/2⌉ ℓ_k + ⌊i/2⌋ · lowLen k`. -/
noncomputable def intervalStart (k i : ℕ) : ℝ :=
  (((i + 1) / 2 : ℕ) : ℝ) * highLen k + ((i / 2 : ℕ) : ℝ) * lowLen k

/-- `x` lies in the high-value region `H^k` (the intervals `I_i` with `i ≤ k` even). -/
def InHigh (k : ℕ) (x : ℝ) : Prop :=
  ∃ i : ℕ, i ≤ k ∧ i % 2 = 0 ∧ intervalStart k i ≤ x ∧ x < intervalStart k i + highLen k

/-- The low value `(1 − (3/2) μ(H^k))/μ(L^k)` of `σ^k_0`. -/
noncomputable def lowValue (k : ℕ) : ℝ :=
  (1 - 3 / 2 * ((numHigh k : ℝ) * highLen k)) / (1 - (numHigh k : ℝ) * highLen k)

/-- The unspiked density `σ^k_0` (Definition 2, eq. (101)). -/
noncomputable def sigma0 (k : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if InHigh k x then 3 / 2 else lowValue k

/-- The spiked density `σ^k_{w;z}` (Definition 2, eq. (102)). -/
noncomputable def sigmaSpike (k : ℕ) (w z : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if z - w < x / highLen k ∧ x / highLen k ≤ z then 2
    else if z < x / highLen k ∧ x / highLen k < z + w then 1
    else sigma0 k x

/-- Definition 3 (p. 48): for the cut vector `x`, a Bob with density `σ^k_{w;z}` weakly prefers
bin `j` of the alternating partition, a Bob with density `σ^k_0` weakly prefers the other bin, and
at least one of the two preferences is strict (the two Bobs are not both indifferent). -/
def Distinguishes (k : ℕ) (w z : ℝ) (x : CutVec k) (j : Fin 2) : Prop :=
  pieceValue (sigmaSpike k w z) (altPiece x.1 j.rev) ≤ pieceValue (sigmaSpike k w z) (altPiece x.1 j) ∧
    pieceValue (sigma0 k) (altPiece x.1 j) ≤ pieceValue (sigma0 k) (altPiece x.1 j.rev) ∧
    (pieceValue (sigmaSpike k w z) (altPiece x.1 j.rev) < pieceValue (sigmaSpike k w z) (altPiece x.1 j) ∨
      pieceValue (sigma0 k) (altPiece x.1 j) < pieceValue (sigma0 k) (altPiece x.1 j.rev))

end DuelingMultiPieces


