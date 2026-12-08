-- Prove2me | Definitions.hex_01.hex_f6.Def_CollectivityEntanglement_Lattice
-- name    : CollectivityEntanglement_Lattice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:11.997579+00:00
-- url     : https://prove2.me/theorems/01f6d9ef-7b2a-5613-82f9-f6fc35ca0d4f
-- title:
--   The cubic box, graph distance, Moore neighbourhoods and geometric square sums
-- statement:
--   The box $\Lambda=\{0,\dots,\ell-1\}^D$ with open or periodic boundary, $n=\ell^D$; the nearest-neighbour graph distance $r_{i,j}$ (ℓ¹, minimum image if periodic); the Moore neighbourhood $S_i$; $\beta=1-\alpha/D$ (S.9); the weights $\mu_{i,j}$ (S.8); $a_D=2^DD^{D-1}$, $a'_D=3^D$, $C_D=2^D(a_D+3^D)$ (S.3); the normalized row sum and $\gamma_0$ (S.10); the square sums $\gamma^{(2\alpha)}_{L,L'}$ (S.60) and $\bar\gamma_L$ (S.66); the internal boundary $\partial X$ (S.1) and the Moore boundary $\partial_ML$; hypercubic blocks (for periodic boundaries blocks may wrap around).
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 1 A, Eqs. (S.1)-(S.3), (S.8)-(S.10), p. 2-3 (PDF 17-18); Eqs. (S.60), (S.66), p. 8 (PDF 23); Proposition 5, p. 14 (PDF 29)

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# The cubic box, distances, Moore neighbourhoods and geometric square sums

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 1 A, pp. 2-3 (PDF 17-18),
Eqs. (S.1)-(S.3), (S.8)-(S.10); Note 2 C, Eqs. (S.60), (S.66), p. 8 (PDF 23); Proposition 5,
p. 14 (PDF 29) (Moore boundary).

**Formalization Note.** `Λ = {0, …, ℓ−1}^D` is `Site D ℓ = Fin D → Fin ℓ`, with `n = ℓ^D` sites.
The distance `r_{i,j}` is the nearest-neighbour graph distance: the `ℓ¹` distance for open
boundaries and the minimum-image `ℓ¹` distance (per coordinate `min(|a−b|, ℓ−|a−b|)`) for periodic
boundaries. The Moore neighbourhood `S_i` is the set of sites `j ≠ i` whose coordinate displacement
from `i` is at most one in every direction (periodic convention for periodic boundaries). The
paper's `β = 1 − α/D` (Eq. (S.9)) is `beta D α`; powers `n^{−β}`, `r^{−α}` are real powers of the
positive reals `n`, `r` (for distinct sites `r ≥ 1` when `ℓ ≥ 2`).
-/

open Classical

/-- Boundary conditions of the box: open or periodic. -/
inductive BC
  | open_
  | periodic
  deriving DecidableEq

/-- The sites of the cubic box `{0, …, ℓ−1}^D`. -/
abbrev Site (D ℓ : ℕ) := Fin D → Fin ℓ

/-- Distance of two coordinates: `|a − b|` (open) or `min(|a − b|, ℓ − |a − b|)` (periodic). -/
def coordDist (bc : BC) (ℓ : ℕ) (a b : Fin ℓ) : ℕ :=
  match bc with
  | BC.open_ => Nat.dist a b
  | BC.periodic => min (Nat.dist a b) (ℓ - Nat.dist a b)

/-- The nearest-neighbour graph distance `r_{i,j}` on the box (ℓ¹, minimum image if periodic). -/
def dist (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : ℕ := ∑ k, coordDist bc ℓ (x k) (y k)

/-- `j ∈ S_i`: `j ≠ i` and the coordinate displacement is at most one in every direction. -/
def IsMoore (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : Prop := x ≠ y ∧ ∀ k, coordDist bc ℓ (x k) (y k) ≤ 1

/-- The number of sites `n = ℓ^D`. -/
def nSites (D ℓ : ℕ) : ℕ := ℓ ^ D

/-- `β := 1 − α/D` (Eq. (S.9)). -/
def beta (D : ℕ) (α : ℝ) : ℝ := 1 - α / D

/-- The weight `µ_{i,j}` of Eq. (S.8): `µ₀` on the Moore neighbourhood, `1` otherwise. -/
def muW (bc : BC) {D ℓ : ℕ} (μ0 : ℝ) (x y : Site D ℓ) : ℝ := if IsMoore bc x y then μ0 else 1

/-- `a_D := 2^D D^{D−1}` (Eq. (S.3)). -/
def aD (D : ℕ) : ℝ := (2 : ℝ) ^ D * (D : ℝ) ^ (D - 1)

/-- `a'_D := 3^D` (Eq. (S.3)). -/
def aD' (D : ℕ) : ℝ := (3 : ℝ) ^ D

/-- `C_D := 2^D (a_D + 3^D)` (p. 3). -/
def CD (D : ℕ) : ℝ := (2 : ℝ) ^ D * (aD D + (3 : ℝ) ^ D)

/-- The normalized coupling row sum of site `x`: `n^{−β} Σ_{j ≠ x} µ_{x,j} r_{x,j}^{−α}`. -/
def kacRowSum (bc : BC) {D ℓ : ℕ} (α μ0 : ℝ) (x : Site D ℓ) : ℝ :=
  (∑ y ∈ (Finset.univ.filter fun y => y ≠ x), muW bc μ0 x y * ((dist bc x y : ℝ) ^ (-α))) /
    ((nSites D ℓ : ℝ) ^ beta D α)

/-- `γ₀ := max_i n^{−β} Σ_{j ≠ i} µ_{i,j} r_{i,j}^{−α}` (Eq. (S.10)). -/
def gamma0 (bc : BC) (D ℓ : ℕ) (α μ0 : ℝ) : ℝ := ⨆ x : Site D ℓ, kacRowSum bc α μ0 x

/-- The weighted square-sum kernel `γ^{(2α)}_{L,L'} := (Σ_{i∈L, j∈L'} µ_{i,j}² r_{i,j}^{−2α})^{1/2}`
(Eq. (S.60)); `γ^{(2α)}_{i,Y} := γ^{(2α)}_{{i},Y}`. -/
def sqSum (bc : BC) {D ℓ : ℕ} (α μ0 : ℝ) (L L' : Finset (Site D ℓ)) : ℝ :=
  Real.sqrt (∑ i ∈ L, ∑ j ∈ L', muW bc μ0 i j ^ 2 * ((dist bc i j : ℝ) ^ (-(2 * α))))

/-- The internal square-sum strength `γ̄_L := max_{i∈L} (Σ_{j∈L∖{i}} µ_{i,j}² r_{i,j}^{−2α})^{1/2}`
(Eq. (S.66)); zero for `|L| ≤ 1`. -/
def gammaBar (bc : BC) {D ℓ : ℕ} (α μ0 : ℝ) (L : Finset (Site D ℓ)) : ℝ :=
  if h : L.Nonempty then L.sup' h (fun i => sqSum bc α μ0 {i} (L.erase i)) else 0

/-- The internal boundary `∂X := {i ∈ X : r_{i,X^c} = 1}` (Eq. (S.1)). -/
def innerBoundary (bc : BC) {D ℓ : ℕ} (X : Finset (Site D ℓ)) : Finset (Site D ℓ) :=
  X.filter fun i => ∃ j, j ∉ X ∧ dist bc i j = 1

/-- The Moore boundary `∂_M L := {i ∈ L : S_i ∩ L^c ≠ ∅}` (Proposition 5). -/
def mooreBoundary (bc : BC) {D ℓ : ℕ} (L : Finset (Site D ℓ)) : Finset (Site D ℓ) :=
  L.filter fun i => ∃ j, j ∉ L ∧ IsMoore bc i j

/-- `L` is a hypercubic block of side `m` in the box: for open boundaries the sites with
`c_k ≤ x_k < c_k + m` for a corner `c` with `c_k + m ≤ ℓ`; for periodic boundaries the sites with
`(x_k − c_k) mod ℓ < m` for a corner `c` and `m ≤ ℓ` (blocks may wrap around). -/
def IsCube (bc : BC) {D ℓ : ℕ} (L : Finset (Site D ℓ)) (m : ℕ) : Prop :=
  match bc with
  | BC.open_ => ∃ c : Fin D → ℕ, (∀ k, c k + m ≤ ℓ) ∧
      ∀ x : Site D ℓ, x ∈ L ↔ ∀ k, c k ≤ (x k : ℕ) ∧ (x k : ℕ) < c k + m
  | BC.periodic => m ≤ ℓ ∧ ∃ c : Fin D → Fin ℓ,
      ∀ x : Site D ℓ, x ∈ L ↔ ∀ k, ((x k : ℕ) + ℓ - (c k : ℕ)) % ℓ < m

end CollectivityEntanglement


