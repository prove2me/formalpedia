-- Prove2me | Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
-- name    : AuctionDualityCert_Grid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:18.28751+00:00
-- url     : https://prove2.me/theorems/7429e014-4934-5640-8db3-f764d2a8d3b6
-- title:
--   Grids $\mathcal G_\Delta$, rounding map $R_\Delta$, cells, and the discretization $D^{\mathcal G}$ (Eq. (1))
-- statement:
--   For an integer $\rho\ge1$ let $\Delta=v_{\max}/\rho$ and $\mathcal G_\Delta=\{\Delta,2\Delta,\dots,v_{\max}\}^{nm}$ (per bidder $\{\Delta,\dots,v_{\max}\}^m$). The rounding-up map is $R_\Delta(v)_{ij}=\Delta\lceil v_{ij}/\Delta\rceil$; the cell of a grid point $w$ is $C(w)=\{v\in V: R_\Delta(v)=w\}$, a product of the per-bidder cells $C_i(w_i)$. The discretized PMF is $f^{\mathcal G}(w)=\int_{C(w)}f(v)\,dv$ (Eq. (1)); by independence $f^{\mathcal G}(w)=\prod_i f^{\mathcal G}_i(w_i)$ with $f^{\mathcal G}_i(t)=\int_{C_i(t)}f_i$. A finite-support setting $E$ is *the discretization* $D^{\mathcal G}$ when bidder $i$'s type set is $\mathrm{supp}(D^{\mathcal G}_i)$ (grid points of positive mass) with PMF $f^{\mathcal G}_i$. The $K$-refined grid is $\mathcal G_{\Delta/K}$; the parent of a fine point is its coarse rounding $R_\Delta$ (Definition 3), and two fine points are cousins (Definition 4) when they have the same offset $R_\Delta(v)-v$.
--
--   **Formalization Note** The ceiling is floored at $1$, so a zero coordinate rounds to $\Delta$ instead of the non-grid value $0$ (a Lebesgue-null change; the first cell is $[0,\Delta]$). The discretization is a relation on the published `DSICCompComp.Supplement.FiniteSetting` (positive PMF on finite type sets) rather than a construction; it determines $E$.
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 2, Eq. (1), pp. 4-5; Definitions 3-4, p. 8

import Mathlib
import Definitions.hex_bb.hex_3d.Def_AuctionDualityCert_Model
import Definitions.hex_8f.hex_2b.Def_DSICCompComp_Supplement_FiniteSetting

open MeasureTheory

namespace AuctionDualityCert

/-- One coordinate of the **rounding-up map** `R_Δ` (arXiv:2606.10112v1, Section 2, p. 4):
`R_Δ(x) = Δ·⌈x/Δ⌉`.

**Formalization Note** The page's formula sends `x = 0` to `0`, which is not a grid point; here the
ceiling is floored at `1`, so `0 ↦ Δ`. The changed set (a coordinate equal to `0`) is Lebesgue-null.
The first cell is `[0, Δ]`, the others `(t − Δ, t]`. -/
noncomputable def roundUp (Δ x : ℝ) : ℝ :=
  Δ * ((max 1 ⌈x / Δ⌉ : ℤ) : ℝ)

/-- `R_Δ` applied coordinatewise to a value vector (arXiv:2606.10112v1, Section 2, p. 4). It is also
the **parent map** `R` of Definition 3 (p. 8) when applied with the coarse mesh to a fine grid
point. -/
noncomputable def roundVec {m : ℕ} (Δ : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j => roundUp Δ (x j)

/-- The offset `δ = R(x) − x` of a fine grid point from its parent; two fine points are **cousins**
(Definition 4, arXiv:2606.10112v1, p. 8) iff they have the same offset. -/
noncomputable def offsetVec {m : ℕ} (Δ : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  roundVec Δ x - x

/-- The per-bidder grid `{Δ, 2Δ, …, v_max}^m` with `Δ = v_max/ρ` (arXiv:2606.10112v1, Section 2,
p. 4). -/
def gridPts (m : ℕ) (vmax : ℝ) (ρ : ℕ) : Set (Fin m → ℝ) :=
  {t | ∀ j, ∃ k : ℕ, 1 ≤ k ∧ k ≤ ρ ∧ t j = k * (vmax / ρ)}

/-- The cell `C_i(t) = {u ∈ V_i : R_Δ(u) = t}` of a per-bidder grid point (arXiv:2606.10112v1,
Section 2, p. 4 and Section 4.2, p. 11). -/
def cell (m : ℕ) (vmax : ℝ) (ρ : ℕ) (t : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {u | u ∈ valSet m vmax ∧ roundVec (vmax / ρ) u = t}

/-- The cell `C(w) = {v ∈ V : R_Δ(v) = w}` of a grid profile `w` (arXiv:2606.10112v1, Section 2,
p. 4). -/
def profileCell (n m : ℕ) (vmax : ℝ) (ρ : ℕ) (w : Fin n → Fin m → ℝ) : Set (Fin n → Fin m → ℝ) :=
  {v | ∀ k, v k ∈ cell m vmax ρ (w k)}

/-- The discretized marginal PMF `f^G_i(t) = ∫_{C_i(t)} f_i` of bidder `i` (arXiv:2606.10112v1,
Eq. (1), p. 5, and Section 4.2, p. 11).

**Formalization Note** The page's Eq. (1) integrates the joint PDF over the profile cell; by
independence and since cells are products, `f^G(w) = ∏_i f^G_i(w_i)` (the joint PMF is
`DSICCompComp.Supplement.jointPMF`). Computed as the `toReal` of a lower integral that is at most `1`. -/
noncomputable def cellMass {n m : ℕ} (M : ValueModel n m) (ρ : ℕ) (i : Fin n) (t : Fin m → ℝ) : ℝ :=
  (∫⁻ u in cell m M.vmax ρ t, ENNReal.ofReal (M.f i u)).toReal

/-- `E` is the **discretization** `D^G` of the value model on the grid `G_Δ`, `Δ = v_max/ρ`
(arXiv:2606.10112v1, Section 2, pp. 4–5): bidder `i`'s type set is `supp(D^G_i)`, the grid points
of positive mass, with PMF `f^G_i`. With `jointPMF` this is the discrete distribution `D^G` on
which the LP (2) is posed.

**Formalization Note** A relation rather than a construction: for every model and grid there is
exactly one such finite setting up to the data `S, f` (the masses sum to `1`). -/
def IsDiscretization {n m : ℕ} (M : ValueModel n m) (ρ : ℕ)
    (E : DSICCompComp.Supplement.FiniteSetting n m) : Prop :=
  (∀ i, (↑(E.S i) : Set (Fin m → ℝ)) = {t | t ∈ gridPts m M.vmax ρ ∧ 0 < cellMass M ρ i t}) ∧
    ∀ i (t : E.S i), E.f i t = cellMass M ρ i t

end AuctionDualityCert


