-- Prove2me | Definitions.hex_ff.hex_47.Def_BulkSpectralGap_Lattices
-- name    : BulkSpectralGap_Lattices
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:06.829258+00:00
-- url     : https://prove2.me/theorems/ff47eb2c-b7c1-5094-a4ce-e49909f99460
-- title:
--   The chain $\mathbb Z$, the lattices $\mathbb Z^D$, nearest-neighbour interactions, and the kagome lattice Heisenberg model
-- statement:
--   Concrete lattices and interactions.
--
--   1. **The chain** $\mathbb Z$ with $\mathrm{dist}(x,y)=|x-y|$ and $\Lambda(L)=\{-L,\dots,L\}$; the lattice $\mathbb Z^D$ with the sup-distance and $\Lambda(L)=\{-L,\dots,L\}^D$.
--   2. **Translation-invariant nearest-neighbour chains.** For $h^{(1)}\in M_q(\mathbb C)$ and $h^{(2)}\in M_{q^2}(\mathbb C)$ the local Hamiltonians are (Eq. (S62))
--   $$H_I=\sum_{i\in I}h^{(1)}_i+\sum_{\{i,i+1\}\subseteq I}h^{(2)}_{i,i+1},$$
--   the first tensor factor of $h^{(2)}$ acting at $i$; interaction length $1$. On $\mathbb Z^2$: an on-site term and separate terms on horizontal and vertical bonds.
--   3. **Kagome lattice** (Section 4.2): the graph $(V,E)$ of corner-sharing triangles, a distinguished vertex $v_0$, graph distance, and
--   $$\Lambda_{\mathrm{kagome}}(L)=\{v\in V:\mathrm{dist}(v,v_0)\le L\}\quad\text{(S130)}.$$
--   4. **KLHM** (Eq. (S131)): spin $\tfrac12$ at each vertex and, for $J>0$,
--   $$H_{\Lambda_{\mathrm{kagome}}(L)}=J\sum_{\langle i,j\rangle\in E:\ i,j\in\Lambda_{\mathrm{kagome}}(L)}\tfrac14\big(X_iX_j+Y_iY_j+Z_iZ_j\big).$$
--
--   These carry Section 3 (the chain), Section 5.2 (the plane) and the kagome bound (S144).
--
--   **Formalization Note** Kagome vertices are $\mathbb Z\times\mathbb Z\times\{0,1,2\}$: cell $(a,b)$ is an up-pointing triangle with corners at $a e_1+b e_2$, $+e_1/2$, $+e_2/2$ ($e_1=(1,0)$, $e_2=(\tfrac12,\tfrac{\sqrt3}2)$); the edges are the sides of the up triangles and of the down triangles $\{(a,b,1),(a+1,b,0),(a+1,b-1,2)\}$, so every vertex has degree $4$; $v_0=(0,0,0)$. Every edge changes each cell coordinate by at most one, so $\Lambda_{\mathrm{kagome}}(L)$ lies in the box $|a|,|b|\le L$, from which it is filtered. Pauli matrices are in the basis $\{|0\rangle,|1\rangle\}$ with $Z=|0\rangle\langle0|-|1\rangle\langle1|$.
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, p. 12 (Λ(L)); Section 3, Eq. (S62), pp. 26-27; Section 4.2, Eqs. (S130)-(S131), pp. 39-41; Section 5.2, p. 47

import Mathlib
import Definitions.hex_bf.hex_a8.Def_BulkSpectralGap_QuasiLocal

open Matrix
open scoped ComplexOrder

noncomputable section

namespace BulkSpectralGap

/-!
# Lattices and translation-invariant nearest-neighbour interactions

arXiv:2606.03836v5: the lattices `Λ(L) = {−L,…,L}^D` (p. 12), the 1D chain `ℤ` with
`Λ(L) = {−L,…,L}` (Section 3, pp. 24–27, Eq. (S62)), 2D translation-invariant nearest-neighbour
interactions on `ℤ²` (Section 5.2, p. 47), and the kagome lattice with the Heisenberg model
(Section 4.2, Eqs. (S130), (S131), pp. 39–41).

**Formalization Note.**
* `chain`: sites `ℤ`, distance `|x − y|`, `Λ(L) = {−L,…,L}`. `cubic D`: sites `ℤ^D`, sup-distance,
  `Λ(L) = {−L,…,L}^D` (the ball of radius `L` for the sup-distance).
* `chainΦ h₁ h₂` is the translation-invariant nearest-neighbour interaction with on-site term
  `h₁ ∈ M_q(ℂ)` on every `{i}` and two-site term `h₂ ∈ M_{q²}(ℂ)` on every `{i, i+1}`, the first
  tensor factor at `i`: `H_I = ∑_{i∈I} h₁_i + ∑_{{i,i+1}⊂I} h₂_{i,i+1}` (Eq. (S62)). Interaction
  length `1`.
* `planarΦ h₁ h_r h_c` on `ℤ²`: on-site `h₁`, horizontal bonds `{x, x+e₀}` carry `h_r`, vertical
  bonds `{x, x+e₁}` carry `h_c` (first tensor factor at `x`).
* Kagome: vertices `ℤ × ℤ × Fin 3` (unit cell `(a,b)` = an up-pointing triangle with corners
  `0, 1, 2` at positions `a e₁ + b e₂`, `+ e₁/2`, `+ e₂/2`, `e₁ = (1,0)`, `e₂ = (1/2, √3/2)`).
  Edges: the three sides of each up triangle and of each down triangle
  `{(a,b,1), (a+1,b,0), (a+1,b−1,2)}`; every vertex has degree 4. The distance is the graph
  distance, `v₀ = (0,0,0)`, and `Λ_kagome(L) = {v : dist(v, v₀) ≤ L}` (Eq. (S130)); since every
  edge changes each cell coordinate by at most `1`, this ball lies in the box `|a|, |b| ≤ L`, from
  which it is filtered.
* `klhm J`: `H = J ∑_{⟨i,j⟩ ∈ E} ¼ (X_iX_j + Y_iY_j + Z_iZ_j)` (Eq. (S131)), interaction length `1`.
-/

/-- The 1D chain `ℤ`, `dist(x,y) = |x − y|`, `Λ(L) = {−L,…,L}`. -/
def chain : SiteSpace ℤ where
  dist x y := (x - y).natAbs
  origin := 0
  ball L := Finset.Icc (-(L : ℤ)) L

/-- The hypercubic lattice `ℤ^D` with the sup-distance, `Λ(L) = {−L,…,L}^D`. -/
def cubic (D : ℕ) : SiteSpace (Fin D → ℤ) where
  dist x y := Finset.univ.sup fun i => (x i - y i).natAbs
  origin := 0
  ball L := Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L

variable {V : Type} [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Membership transported along an equality of regions. -/
theorem mem_of_eq {W : Type} {S T : Finset W} {i : W} (h : S = T) (hi : i ∈ T) : i ∈ S := h ▸ hi

/-- An on-site matrix `m` as an element of `A_S` for a region `S ∋ u` that is exactly `{u}`. -/
def oneSiteOn (S : Finset V) (u : V) (hu : u ∈ S) (m : Matrix Q Q ℂ) : Obs Q S :=
  fun σ τ => m (σ ⟨u, hu⟩) (τ ⟨u, hu⟩)

/-- A two-site matrix `h ∈ M_{q²}(ℂ)` (first factor at `u`, second at `v`) as an element of `A_S`
for a region that is exactly `{u, v}`. -/
def twoSiteOn (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (h : Matrix (Q × Q) (Q × Q) ℂ) :
    Obs Q S :=
  fun σ τ => h (σ ⟨u, hu⟩, σ ⟨v, hv⟩) (τ ⟨u, hu⟩, τ ⟨v, hv⟩)

open Classical in
/-- Translation-invariant nearest-neighbour interaction on `ℤ` (Eq. (S62)). -/
def chainΦ (h₁ : Matrix Q Q ℂ) (h₂ : Matrix (Q × Q) (Q × Q) ℂ) (S : Finset ℤ) : Obs Q S :=
  if h : ∃ i, S = {i} then
    oneSiteOn S (Classical.choose h) (mem_of_eq (Classical.choose_spec h) (by simp)) h₁
  else if h' : ∃ i, S = {i, i + 1} then
    twoSiteOn S (Classical.choose h') (Classical.choose h' + 1)
      (mem_of_eq (Classical.choose_spec h') (by simp))
      (mem_of_eq (Classical.choose_spec h') (by simp)) h₂
  else 0

/-- The 1D translation-invariant nearest-neighbour system with terms `h₁, h₂` (interaction
length `1`). -/
def chainDyn (h₁ : Matrix Q Q ℂ) (h₂ : Matrix (Q × Q) (Q × Q) ℂ) : Dyn ℤ Q :=
  ⟨chain, chainΦ h₁ h₂, 1⟩

/-- Unit vector `e_k` of `ℤ²`. -/
def unitVec (k : Fin 2) : Fin 2 → ℤ := Pi.single k 1

open Classical in
/-- Translation-invariant nearest-neighbour interaction on `ℤ²`: on-site `h₁`, horizontal bonds
`h_r`, vertical bonds `h_c`. -/
def planarΦ (h₁ : Matrix Q Q ℂ) (hr hc : Matrix (Q × Q) (Q × Q) ℂ) (S : Finset (Fin 2 → ℤ)) :
    Obs Q S :=
  if h : ∃ x, S = {x} then
    oneSiteOn S (Classical.choose h) (mem_of_eq (Classical.choose_spec h) (by simp)) h₁
  else if h' : ∃ x, S = {x, x + unitVec 0} then
    twoSiteOn S (Classical.choose h') (Classical.choose h' + unitVec 0)
      (mem_of_eq (Classical.choose_spec h') (by simp))
      (mem_of_eq (Classical.choose_spec h') (by simp)) hr
  else if h'' : ∃ x, S = {x, x + unitVec 1} then
    twoSiteOn S (Classical.choose h'') (Classical.choose h'' + unitVec 1)
      (mem_of_eq (Classical.choose_spec h'') (by simp))
      (mem_of_eq (Classical.choose_spec h'') (by simp)) hc
  else 0

/-- The 2D translation-invariant nearest-neighbour system on `ℤ²` with `Λ(L) = {−L,…,L}²`. -/
def planarDyn (h₁ : Matrix Q Q ℂ) (hr hc : Matrix (Q × Q) (Q × Q) ℂ) : Dyn (Fin 2 → ℤ) Q :=
  ⟨cubic 2, planarΦ h₁ hr hc, 1⟩

/-! ## Pauli matrices and the kagome lattice Heisenberg model -/

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z = |0⟩⟨0| − |1⟩⟨1|`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Kagome vertices: unit cell `(a, b) ∈ ℤ²` and corner `0, 1, 2`. -/
abbrev KagomeV := ℤ × ℤ × Fin 3

/-- The (oriented) kagome bonds: sides of the up triangle of cell `(a,b)` and of the down
triangle `{(a,b,1), (a+1,b,0), (a+1,b−1,2)}`. -/
def kagomeRel : KagomeV → KagomeV → Prop
  | (a, b, k), (a', b', k') =>
    (a' = a ∧ b' = b ∧ k ≠ k') ∨
    (k = 1 ∧ k' = 0 ∧ a' = a + 1 ∧ b' = b) ∨
    (k = 1 ∧ k' = 2 ∧ a' = a + 1 ∧ b' = b - 1) ∨
    (k = 0 ∧ k' = 2 ∧ a' = a ∧ b' = b - 1)

/-- The kagome graph `(V, E)` (Fig. S1). -/
def kagomeGraph : SimpleGraph KagomeV := SimpleGraph.fromRel kagomeRel

open Classical in
/-- The kagome lattice with graph distance, `v₀ = (0,0,0)` and `Λ_kagome(L)` (Eq. (S130)). -/
def kagome : SiteSpace KagomeV where
  dist := kagomeGraph.dist
  origin := (0, 0, 0)
  ball L := ((Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L) ×ˢ Finset.univ).filter
    fun v => kagomeGraph.dist (0, 0, 0) v ≤ L

open Classical in
/-- The KLHM interaction (Eq. (S131)): `Φ({i,j}) = J · ¼ (X_iX_j + Y_iY_j + Z_iZ_j)` on every edge
`⟨i,j⟩ ∈ E`, zero otherwise. -/
def klhmΦ (J : ℝ) (S : Finset KagomeV) : Obs (Fin 2) S :=
  if ∃ u ∈ S, ∃ v ∈ S, kagomeGraph.Adj u v ∧ S = {u, v} then
    fun σ τ => (J : ℂ) * (1 / 4) *
      ((∏ y : ↥S, pauliX (σ y) (τ y)) + (∏ y : ↥S, pauliY (σ y) (τ y)) +
        (∏ y : ↥S, pauliZ (σ y) (τ y)))
  else 0

/-- The spin-1/2 kagome lattice Heisenberg antiferromagnet with coupling `J` (interaction
length `1`). -/
def klhm (J : ℝ) : Dyn KagomeV (Fin 2) := ⟨kagome, klhmΦ J, 1⟩

end BulkSpectralGap


