-- Prove2me | Definitions.hex_0d.hex_86.Def_TransvCZAlmostGood_Simplicial
-- name    : TransvCZAlmostGood_Simplicial
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:42.810311+00:00
-- url     : https://prove2.me/theorems/0d861dbc-7bb2-5872-b1be-3555d07adcb3
-- title:
--   Cup and cap products on sheaved simplicial complexes
-- statement:
--   A finite **simplicial complex with ordered vertices** is a family of nonempty finite vertex sets closed under nonempty subsets, where the vertex set carries a partial order in which every simplex is a chain; a $k$-simplex is written $\sigma=[v_0,\dots,v_k]$ with $v_0<\dots<v_k$. For $\sigma=[v_0,\dots,v_{p+q}]$ let ${}_p\sigma=[v_0,\dots,v_p]$ be the front $p$-face and $\sigma_q=[v_p,\dots,v_{p+q}]$ the back $q$-face.
--
--   For sheaves $\mathcal F,\mathcal G$ on the face poset, the **cup product** $\smile:C^p(X,\mathcal F)\times C^q(X,\mathcal G)\to C^{p+q}(X,\mathcal F\otimes\mathcal G)$ is
--   $$(\alpha\smile\beta)(\sigma)=\mathcal F_{{}_p\sigma,\sigma}(\alpha({}_p\sigma))\otimes\mathcal G_{\sigma_q,\sigma}(\beta(\sigma_q)),$$
--   and the **cap product** $\frown:C^p(X,\mathcal F)\times C_{p+q}(X,\mathcal F\otimes\mathcal G)\to C_q(X,\mathcal G)$ is
--   $$\alpha\frown x=\sum_{\sigma\in X(p+q)}\mathcal G^T_{\sigma_q,\sigma}\big\langle\mathcal F_{{}_p\sigma,\sigma}\,\alpha({}_p\sigma),x(\sigma)\big\rangle_{\mathcal F}\cdot\sigma_q .$$
--
--   **Formalization Note** A total order on the vertices is the usual special case; the barycentric subdivision of a cell poset (ordered by the cell order) is another. The partial pairing $\langle f,x(\sigma)\rangle_{\mathcal F}\in\mathcal G_\sigma^*$ is $g\mapsto x(\sigma)(f\otimes g)$. The cup product is $0$ on simplices of dimension other than $p+q$.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definitions 3.1 and 3.3, eqs. (3.1)–(3.2), (3.8)–(3.9), pp. 9–10

import Mathlib
import Definitions.hex_db.hex_08.Def_TransvCZAlmostGood_CellPoset

namespace TransvCZAlmostGood

open Classical TensorProduct

/-- A finite **simplicial complex with ordered vertices** (the setting of Definitions 3.1 and 3.3,
Li–Li–Liu, arXiv:2604.01874v2, p. 9–10): a family of nonempty finite vertex sets, closed under
nonempty subsets, on a vertex type carrying a partial order in which every simplex is a chain, so a
simplex is written `[v_0, …, v_k]` with `v_0 < ⋯ < v_k`. A total order on the vertices is the usual
special case; the barycentric subdivision of a cell poset (Definition 3.5) is another. -/
structure OSC (V : Type) [PartialOrder V] where
  /-- The simplices. -/
  faces : Set (Finset V)
  nonempty : ∀ s ∈ faces, s.Nonempty
  chain : ∀ s ∈ faces, IsChain (· ≤ ·) (s : Set V)
  down : ∀ s ∈ faces, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ faces

variable {V : Type} [PartialOrder V]

/-- The simplices of `L`, ordered by inclusion (the face poset of `L`). -/
def OSC.Simp (L : OSC V) : Type := {s : Finset V // s ∈ L.faces}

instance (L : OSC V) : PartialOrder L.Simp :=
  inferInstanceAs (PartialOrder {s : Finset V // s ∈ L.faces})

noncomputable instance (L : OSC V) [Fintype V] : Fintype L.Simp :=
  inferInstanceAs (Fintype {s : Finset V // s ∈ L.faces})

/-- A `k`-simplex has dimension `k` (it has `k + 1` vertices). -/
instance (L : OSC V) [Fintype V] : CellPoset L.Simp := ⟨fun s => s.1.card - 1⟩

/-- The rank of a vertex `v` in the simplex `s`: the number of vertices of `s` below `v`. -/
noncomputable def vrank (s : Finset V) (v : V) : ℕ := (s.filter (· < v)).card

/-- The **front `p`-face** `_pσ = [v_0, …, v_p]` of `σ = [v_0, …, v_k]` (Definition 3.1). -/
noncomputable def frontFace (s : Finset V) (p : ℕ) : Finset V := s.filter (fun v => vrank s v ≤ p)

/-- The **back face** `σ_q = [v_p, …, v_k]` of `σ = [v_0, …, v_k]` starting at the vertex of rank `p`
(Definition 3.1, with `k = p + q`). -/
noncomputable def backFace (s : Finset V) (p : ℕ) : Finset V := s.filter (fun v => p ≤ vrank s v)

variable [Fintype V] {K : Type} [Field K]

/-- The **cup product** on a sheaved simplicial complex (Definition 3.1, eq. (3.2)):
`⌣ : C^p(L, F) × C^q(L, G) → C^{p+q}(L, F ⊗ G)`,
`(α ⌣ β)(σ) = F_{_pσ,σ}(α(_pσ)) ⊗ G_{σ_q,σ}(β(σ_q))` for every `(p+q)`-simplex `σ`, and `0` on simplices
of other dimensions. -/
noncomputable def simpCup (L : OSC V) (p q : ℕ) (F G : PSheaf K L.Simp)
    (α : Cochain F) (β : Cochain G) : Cochain (F.tensor G) := fun σ =>
  if σ.1.card = p + q + 1 then
    if h1 : frontFace σ.1 p ∈ L.faces then
      if h2 : backFace σ.1 p ∈ L.faces then
        F.map (show (⟨frontFace σ.1 p, h1⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
            (α ⟨frontFace σ.1 p, h1⟩) ⊗ₜ[K]
          G.map (show (⟨backFace σ.1 p, h2⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
            (β ⟨backFace σ.1 p, h2⟩)
      else 0
    else 0
  else 0

/-- The **cap product** on a sheaved simplicial complex (Definition 3.3, eq. (3.9)):
`⌢ : C^p(L, F) × C_{p+q}(L, F ⊗ G) → C_q(L, G)`,
`α ⌢ x = Σ_{σ ∈ L(p+q)} G^T_{σ_q,σ} ⟨F_{_pσ,σ} α(_pσ), x(σ)⟩_F · σ_q`, where for `f ∈ F_σ` the partial
pairing `⟨f, x(σ)⟩_F ∈ G_σ^*` is `g ↦ x(σ)(f ⊗ g)`. -/
noncomputable def simpCap (L : OSC V) (p q : ℕ) (F G : PSheaf K L.Simp)
    (α : Cochain F) (x : Chain (F.tensor G)) : Chain G := fun τ =>
  ∑ σ : L.Simp,
    if hσ : σ.1.card = p + q + 1 ∧ backFace σ.1 p = τ.1 then
      if h1 : frontFace σ.1 p ∈ L.faces then
        (G.map (show τ ≤ σ from by
          have h := Finset.filter_subset (fun v => p ≤ vrank σ.1 v) σ.1
          rw [show σ.1.filter (fun v => p ≤ vrank σ.1 v) = τ.1 from hσ.2] at h
          exact h)).dualMap
          ((x σ).comp (TensorProduct.mk K (F.obj σ) (G.obj σ)
            (F.map (show (⟨frontFace σ.1 p, h1⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
              (α ⟨frontFace σ.1 p, h1⟩))))
      else 0
    else 0

end TransvCZAlmostGood


