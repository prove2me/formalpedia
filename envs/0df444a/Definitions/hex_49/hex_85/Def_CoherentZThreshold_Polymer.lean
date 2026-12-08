-- Prove2me | Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
-- name    : CoherentZThreshold_Polymer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:24.560665+00:00
-- url     : https://prove2.me/theorems/498502f5-a6c1-5a9d-a3d4-6a5d310e8935
-- title:
--   Adjacency graph $\mathcal G_X$, polymers, compatibility, activities, cluster series, majorants $z_\gamma$, $x_b$ and $\delta_{\mathrm{th}}$
-- statement:
--   The **adjacency graph** $\mathcal G_X$ of $H_X$ has vertices $[n]$ and an edge $\{j,j'\}$ iff $j\ne j'$ and some row of $H_X$ has both $j$ and $j'$ in its support; $\deg(j)$ is the number of neighbours. $S\subseteq[n]$ is **connected** if any two of its vertices are joined by a path of $\mathcal G_X$ inside $S$ (113); a **connected component** of $S$ is an equivalence class of this relation. Disjoint sets are **adjacent** if an edge joins them.
--
--   A **polymer** is a nonempty connected $\gamma\subseteq[n]$ with $\mathbf 1_\gamma H_X^\top=0$; polymers are **compatible** iff disjoint and nonadjacent (so every polymer is incompatible with itself). The **activity** is $w^{\alpha|\mu}_\gamma(\mathbf x)=\prod_{j\in\gamma}[\mathrm i\tan(2\theta_j)(-1)^{(\alpha O_X)_j}I^\mu_j(\mathbf x)]$ (115). The partition function is the sum over finite sets of pairwise compatible polymers of the product of activities (empty set: 1). With the Ursell function $\phi^T$ (120) of the incompatibility graph of an ordered tuple,
--   $$L_{\alpha|\mu}(\mathbf x)=\sum_{m\ge1}\frac1{m!}\sum_{\gamma_1,\dots,\gamma_m}\phi^T(\gamma_1,\dots,\gamma_m)\prod_{a=1}^mw^{\alpha|\mu}_{\gamma_a}(\mathbf x)\quad(121).$$
--   The majorants are $z_\gamma=(\delta e^b)^{|\gamma|}$ (126), $x_b=\delta e^{b+1}$ (127), and the threshold is $\delta_{\mathrm{th}}=1/(e[(e+1)c(r-1)+1])$ (62).
--
--   **Formalization Note** The polymer model is the published `RandKSATSample.Main` polymer model (partition function `partitionFn`, Ursell function `ursell`, cluster series `clusterSeries` as a `tsum` over ordered tuples of length $\ge1$, pinned sum `pinnedTerm`), instantiated with the finite type of polymers and the relation "not (disjoint and nonadjacent)". The activity is defined for any set of positions. `clusterAbsTerm` is the term $(1/m!)|\phi^T|\prod_az_{\gamma_a}$ of the majorant sum (134).
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Sec. VII B, Eqs. (112)–(115), p. 12–13; Sec. VIII A–B, Eqs. (120)–(121), (126)–(127), p. 14–15; Eq. (62), p. 7

import Mathlib
import Definitions.hex_00.hex_da.Def_RandKSATSample_Main_PolymerModel
import Definitions.hex_e8.hex_e2.Def_CoherentZThreshold_Fourier

open Matrix

namespace CoherentZThreshold

/-!
# The adjacency graph `G_X`, polymers, activities and the cluster series

Tamiya and Koashi, arXiv:2609.20708v1, Sec. VII B, Eqs. (112)–(115), pp. 12–13; Sec. VIII A,
Eqs. (120)–(121), p. 14; Sec. VIII B, Eqs. (126)–(127), p. 15.

The abstract polymer model (partition function, Ursell function, cluster series and the pinned
sum) is the published `RandKSATSample.Main` polymer model, instantiated with the polymers of
`G_X` and the incompatibility relation "not (disjoint and nonadjacent)".
-/

noncomputable section

open Classical

variable {n mX mZ k : ℕ}

/-- p. 12: the adjacency graph `G_X` of `H_X`: vertices `[n]`, and `{j, j'}` is an edge iff
`j ≠ j'` and some X-type check `h_X^{(i)}` has both `j` and `j'` in its support
(`SimpleGraph.fromRel r` has `Adj j j' ↔ j ≠ j' ∧ (r j j' ∨ r j' j)`, and `r` here is symmetric). -/
def adjGraph {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun j j' => ∃ i, H i j ≠ 0 ∧ H i j' ≠ 0

/-- p. 12: the degree `deg(j) = |{j' : {j, j'} ∈ E}|` of a vertex of `G_X`. -/
def degree {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun j' => (adjGraph H).Adj j j').card

/-- Eq. (113): `S ⊆ [n]` is connected in `G_X`: any two of its vertices are joined by a path of
`G_X` all of whose vertices lie in `S`. -/
def IsConnectedSet {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n)) : Prop :=
  ∀ j j' : (S : Set (Fin n)), ((adjGraph H).induce (S : Set (Fin n))).Reachable j j'

/-- p. 12: `γ` is a connected component of `S` in `G_X`: a nonempty connected subset of `S` that
contains every vertex of `S` adjacent to one of its vertices (an equivalence class of the
relation (113) on `S`). -/
def IsComponent {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S γ : Finset (Fin n)) : Prop :=
  γ ⊆ S ∧ γ.Nonempty ∧ IsConnectedSet H γ ∧
    ∀ j ∈ γ, ∀ j' ∈ S, (adjGraph H).Adj j j' → j' ∈ γ

/-- p. 13: a polymer is a nonempty subset `γ ⊆ [n]`, connected in `G_X`, whose indicator vector is
a zero-syndrome vector, `1_γ H_Xᵀ = 0`. -/
def IsPolymer {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ : Finset (Fin n)) : Prop :=
  γ.Nonempty ∧ IsConnectedSet H γ ∧ H *ᵥ indicator γ = 0

/-- The (finite) set of polymers of `H_X`. -/
abbrev Polymer {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Type :=
  {γ : Finset (Fin n) // IsPolymer H γ}

instance instFintypePolymer {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Fintype (Polymer H) :=
  Fintype.ofFinite _

/-- p. 12: disjoint subsets `γ, γ'` are adjacent in `G_X` if some `j ∈ γ`, `j' ∈ γ'` form an edge. -/
def AdjacentSets {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ γ' : Finset (Fin n)) : Prop :=
  ∃ j ∈ γ, ∃ j' ∈ γ', (adjGraph H).Adj j j'

/-- p. 13: polymers are compatible (`γ ∼ γ'`) iff they are disjoint and nonadjacent; the
incompatibility relation `γ ≁ γ'` is its negation (every polymer is incompatible with itself). -/
def Incompatible {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ γ' : Polymer H) : Prop :=
  ¬ (Disjoint γ.1 γ'.1 ∧ ¬ AdjacentSets H γ.1 γ'.1)

instance instDecRelIncompatible {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    DecidableRel (Incompatible H) :=
  fun _ _ => Classical.propDecidable _

/-- Eq. (115): the activity
`w^{α|µ}_γ(x) = ∏_{j ∈ γ} [i tan(2θⱼ) (−1)^{(αO_X)ⱼ} I^µ_j(x)]`, for any set of positions `γ`. -/
def activity (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α μ : F2Vec k) (γ : Finset (Fin n))
    (x : F2Vec mX) : ℂ :=
  ∏ j ∈ γ, Complex.I * (Real.tan (2 * θ j) : ℂ) * sgn ((α ᵥ* C.OX) j) * (Iind C μ j x : ℂ)

/-- The partition function of the polymer model (sum over finite sets of pairwise compatible
polymers of the product of activities; the empty set contributes `1`), Sec. VII B, p. 12. -/
def polymerPartition (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α μ : F2Vec k) (x : F2Vec mX) : ℂ :=
  RandKSATSample.Main.partitionFn (Incompatible C.HX) (fun γ => activity C θ α μ γ.1 x)

/-- Eq. (121): the cluster series
`L_{α|µ}(x) = Σ_{m ≥ 1} (1/m!) Σ_{γ₁,…,γ_m} φ^T(γ₁,…,γ_m) ∏_a w^{α|µ}_{γ_a}(x)`, the sum over ordered
tuples of polymers (repetitions allowed) of the published `clusterSeries`, with the Ursell
function (120) of the incompatibility graph. -/
def clusterL (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α μ : F2Vec k) (x : F2Vec mX) : ℂ :=
  RandKSATSample.Main.clusterSeries (Incompatible C.HX) (fun γ => activity C θ α μ γ.1 x)

/-- Eq. (126): the majorants `z_γ = (δ e^b)^{|γ|}`, with `δ` from Eq. (48). -/
def zMaj (θ : Fin n → ℝ) (b : ℝ) (γ : Finset (Fin n)) : ℝ :=
  (deltaMax θ * Real.exp b) ^ γ.card

/-- Eq. (127): `x_b = δ e^{b+1}`. -/
def xb (θ : Fin n → ℝ) (b : ℝ) : ℝ := deltaMax θ * Real.exp (b + 1)

/-- Eq. (62): the threshold `δ_th = 1/(e[(e + 1)∆₀ + 1])` with `∆₀ = c(r − 1)` for `(r, c)`-QLDPC
codes (Theorem 1, p. 7); `r − 1` is real subtraction. -/
def deltaTh (r c : ℕ) : ℝ :=
  1 / (Real.exp 1 * ((Real.exp 1 + 1) * ((c : ℝ) * ((r : ℝ) - 1)) + 1))

/-- The majorant term of the cluster sum on the left of Eq. (134) for the tuple `Γ` of length
`m = ℓ' + 1`: `(1/m!) |φ^T(γ₁,…,γ_m)| ∏_a u_{γ_a}`. -/
def clusterAbsTerm {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Polymer H → ℝ)
    (Γ : RandKSATSample.Main.ClusterLabel (Polymer H)) : ℝ :=
  (1 / ((Γ.1 + 1).factorial : ℝ)) *
    |((RandKSATSample.Main.ursell (Incompatible H) Γ.2 : ℤ) : ℝ)| * ∏ i, u (Γ.2 i)

end

end CoherentZThreshold


