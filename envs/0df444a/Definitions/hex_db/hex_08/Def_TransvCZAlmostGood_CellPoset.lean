-- Prove2me | Definitions.hex_db.hex_08.Def_TransvCZAlmostGood_CellPoset
-- name    : TransvCZAlmostGood_CellPoset
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:37.516389+00:00
-- url     : https://prove2.me/theorems/db0869f5-1c8e-5d74-84d4-c5b2b79d0b1f
-- title:
--   Cell posets, regular cell posets, and sheaved (co)chain complexes
-- statement:
--   A **cell poset** is a finite poset $X$ of cells, $\sigma\le\tau$ meaning that $\sigma$ lies in the closure of $\tau$, with a dimension $\dim\sigma\in\mathbb N$ for every cell. Write $\sigma\lessdot\tau$ ("$\sigma$ and $\tau$ are joined") when $\sigma<\tau$ and $\dim\tau=\dim\sigma+1$, and $X_{\le\sigma}$ for the closed cell.
--
--   A cell poset is **regular** when it has the combinatorial properties of the face poset of a finite regular cell complex used in the paper:
--   1. $\dim$ is strictly monotone and increases by exactly one along every covering relation;
--   2. for $\sigma<\pi$ with $\dim\pi=\dim\sigma+2$ the number of $\tau$ with $\sigma\lessdot\tau\lessdot\pi$ is even (incidence numbers $0,\pm1$);
--   3. every $1$-cell is joined to exactly two $0$-cells;
--   4. every closed cell $X_{\le\sigma}$ has the $\mathbb F_2$-homology of a point (its reduced cellular homology vanishes).
--
--   With coefficients in a field $K$ of characteristic $2$, the scalar boundary is $\partial\sigma=\sum_{\tau\lessdot\sigma}\tau$. For a sheaf $\mathcal F$ on $X$, the cochains are $C^\bullet(X,\mathcal F)=\bigoplus_\sigma\mathcal F_\sigma$ with coboundary
--   $$(\delta\alpha)(\sigma')=\sum_{\sigma\lessdot\sigma'}\mathcal F_{\sigma,\sigma'}(\alpha(\sigma)),$$
--   the chains are the dual spaces $\bigoplus_\sigma\mathcal F_\sigma^*$ with $\partial$ the transpose of $\delta$, and $\langle\alpha,x\rangle=\sum_\sigma x(\sigma)(\alpha(\sigma))$. Degree-$p$ (co)chains, cocycles, coboundaries and cycles are defined as usual.
--
--   **Formalization Note** All degrees are kept in one space; `IsDeg p` selects degree $p$. The paper identifies $\mathcal F_\sigma^*$ with $\mathcal F_\sigma$ through a basis; here chains are dual vectors and $\mathcal F^T$ is the dual map. Regularity is the combinatorial model of Definition 2.1 (every face poset of a finite regular cell complex satisfies 1–4).
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definitions 2.1–2.2, 2.10–2.11, eqs. (2.19)–(2.21), pp. 4–7

import Mathlib
import Definitions.hex_b2.hex_83.Def_TransvCZAlmostGood_Sheaf

namespace TransvCZAlmostGood

open Classical

/-- A **cell poset** (Li–Li–Liu, arXiv:2604.01874v2, Definition 2.2, p. 4): a finite poset of cells
(`σ ≤ τ` iff `σ` lies in the closure of `τ`) together with the dimension `dim σ` of each cell.
The axioms a face poset of a finite regular cell complex satisfies are collected separately in
`IsRegularCellPoset`. -/
class CellPoset (X : Type) [PartialOrder X] [Fintype X] where
  /-- The dimension of a cell. -/
  dim : X → ℕ

export CellPoset (dim)

variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]

/-- `σ ⋖ τ` in the paper's notation ("`σ` and `τ` are joined", Definition 2.2, p. 4):
`σ < τ` and `dim τ = dim σ + 1`. -/
def Joined (σ τ : X) : Prop := σ < τ ∧ dim τ = dim σ + 1

/-- The scalar cellular boundary map on `C_•(X; K) = (X → K)` (all degrees at once). Over a field of
characteristic `2` with incidence numbers `0, ±1` (p. 4) it is `∂σ = Σ_{τ ⋖ σ} τ`, i.e.
`(∂x)(τ) = Σ_{σ : τ ⋖ σ} x(σ)`. -/
noncomputable def bdry (K : Type) [Field K] : (X → K) →ₗ[K] (X → K) where
  toFun x τ := ∑ σ ∈ Finset.univ.filter (fun σ => Joined τ σ), x σ
  map_add' x y := by
    funext τ
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    funext τ
    simp [Finset.mul_sum]

/-- The closed cell `X_{≤σ}` (p. 4). -/
def below (σ : X) : Set X := {τ | τ ≤ σ}

/-- A scalar chain `x` is homogeneous of degree `k` and supported in the set `S` of cells. -/
def ChainIn {K : Type} [Zero K] (S : Set X) (k : ℕ) (x : X → K) : Prop :=
  ∀ τ, x τ ≠ 0 → τ ∈ S ∧ dim τ = k

/-- The closed cell `X_{≤σ}` has the `𝔽₂`-homology of a point (reduced homology zero): every
`k`-cycle supported in `X_{≤σ}` (for `k = 0`: every `0`-chain whose coefficients sum to zero) is the
boundary of a `(k+1)`-chain supported in `X_{≤σ}`. This is what "the closure of each cell is
homeomorphic to a closed ball" (p. 4) gives for cellular homology. -/
def ClosedCellAcyclic (σ : X) : Prop :=
  ∀ (k : ℕ) (x : X → ZMod 2), ChainIn (below σ) k x → bdry (ZMod 2) x = 0 →
    (k = 0 → ∑ τ, x τ = 0) →
    ∃ y : X → ZMod 2, ChainIn (below σ) (k + 1) y ∧ bdry (ZMod 2) y = x

/-- A **regular cell poset**: the combinatorial properties of the face poset of a finite regular cell
complex used in the paper (Definitions 2.1–2.2 and the convention on incidence numbers, p. 4):
1. dimension is strictly monotone and goes up by exactly one along every covering relation;
2. for `σ < π` with `dim π = dim σ + 2` there is an even number of `τ` with `σ ⋖ τ ⋖ π`;
3. every `1`-cell is joined to exactly two `0`-cells;
4. every closed cell `X_{≤σ}` is acyclic (homology of a point) over `𝔽₂`. -/
structure IsRegularCellPoset (X : Type) [PartialOrder X] [Fintype X] [CellPoset X] : Prop where
  dim_strictMono : StrictMono (dim : X → ℕ)
  dim_covBy : ∀ σ τ : X, σ ⋖ τ → dim τ = dim σ + 1
  diamond_even : ∀ σ π : X, σ < π → dim π = dim σ + 2 →
    Even (Finset.univ.filter (fun τ => Joined σ τ ∧ Joined τ π)).card
  edge_two : ∀ e : X, dim e = 1 → (Finset.univ.filter (fun v => Joined v e)).card = 2
  acyclic : ∀ σ : X, ClosedCellAcyclic σ

section Sheaved

variable {K : Type} [Field K]

/-- Sheaved cochains `C^•(X, F) = ⊕_σ F_σ` (eq. (2.19), all degrees at once). -/
abbrev Cochain (F : PSheaf K X) : Type := (σ : X) → F.obj σ

/-- Sheaved chains `C_•(X, F)`: the dual of the cochains, `⊕_σ F_σ^*` (Definition 2.10, eq. (2.21);
the paper identifies `F_σ^*` with `F_σ` through a basis, so that `F^T` is a transpose). -/
abbrev Chain (F : PSheaf K X) : Type := (σ : X) → Module.Dual K (F.obj σ)

/-- The sheaved coboundary map (eq. (2.20)): `(δα)(σ') = Σ_{σ ⋖ σ'} F_{σ,σ'}(α(σ))`. -/
noncomputable def coboundary (F : PSheaf K X) : Cochain F →ₗ[K] Cochain F where
  toFun α τ := ∑ σ : {σ : X // Joined σ τ}, F.map σ.2.1.le (α σ)
  map_add' α β := by
    funext τ
    simp [Finset.sum_add_distrib]
  map_smul' c α := by
    funext τ
    simp [Finset.smul_sum]

/-- The sheaved boundary map (eq. (2.21)), the transpose of `δ`:
`(∂x)(σ'') = Σ_{σ ⋗ σ''} F_{σ'',σ}^T(x(σ))`. -/
noncomputable def boundary (F : PSheaf K X) : Chain F →ₗ[K] Chain F where
  toFun x σ := ∑ τ : {τ : X // Joined σ τ}, (F.map τ.2.1.le).dualMap (x τ)
  map_add' x y := by
    funext σ
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    funext σ
    simp [Finset.smul_sum]

/-- The evaluation pairing `⟨α, x⟩ = Σ_σ x(σ)(α(σ))` between cochains and chains (eq. (2.13)). -/
noncomputable def pairing (F : PSheaf K X) (α : Cochain F) (x : Chain F) : K :=
  ∑ σ, x σ (α σ)

/-- A cochain lies in `C^p(X, F)`: it vanishes off the `p`-cells. -/
def IsDeg {F : PSheaf K X} (p : ℕ) (α : Cochain F) : Prop := ∀ σ, dim σ ≠ p → α σ = 0

/-- A chain lies in `C_p(X, F)`: it vanishes off the `p`-cells. -/
def IsChainDeg {F : PSheaf K X} (p : ℕ) (x : Chain F) : Prop := ∀ σ, dim σ ≠ p → x σ = 0

/-- A `p`-cocycle: a degree-`p` cochain with `δα = 0` (Definition 2.11). -/
def IsCocycle {F : PSheaf K X} (p : ℕ) (α : Cochain F) : Prop := IsDeg p α ∧ coboundary F α = 0

/-- A `p`-coboundary: a degree-`p` cochain in the image of `δ` (Definition 2.11). -/
def IsCoboundary {F : PSheaf K X} (p : ℕ) (y : Cochain F) : Prop :=
  IsDeg p y ∧ ∃ w, y = coboundary F w

/-- A `p`-cycle: a degree-`p` chain with `∂x = 0` (Definition 2.11). -/
def IsCycle {F : PSheaf K X} (p : ℕ) (x : Chain F) : Prop := IsChainDeg p x ∧ boundary F x = 0

end Sheaved

end TransvCZAlmostGood


