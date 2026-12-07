-- Prove2me | Definitions.hex_b2.hex_83.Def_TransvCZAlmostGood_Sheaf
-- name    : TransvCZAlmostGood_Sheaf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:01.769658+00:00
-- url     : https://prove2.me/theorems/b283031d-bb5a-5fc2-a6cb-f7902252bd7b
-- title:
--   Sheaves on a poset: pullback, tensor and external tensor product
-- statement:
--   Fix a field $K$ (in the paper a finite field $\mathbb F_q$ of characteristic $2$). A **sheaf** $\mathcal F$ on a poset $X$ (with the Alexandrov topology) assigns to every $\sigma\in X$ a finite-dimensional $K$-vector space $\mathcal F_\sigma$ and to every $\sigma\le\sigma'$ a linear map $\mathcal F_{\sigma,\sigma'}:\mathcal F_\sigma\to\mathcal F_{\sigma'}$ such that $\mathcal F_{\sigma,\sigma}=\mathrm{id}$ and $\mathcal F_{\sigma,\sigma''}=\mathcal F_{\sigma',\sigma''}\circ\mathcal F_{\sigma,\sigma'}$.
--
--   1. **Pullback.** For an order-preserving $f:X\to Y$ and a sheaf $\mathcal G$ on $Y$, $(f^*\mathcal G)_\sigma=\mathcal G_{f(\sigma)}$ and $(f^*\mathcal G)_{\sigma,\sigma'}=\mathcal G_{f(\sigma),f(\sigma')}$.
--   2. **Tensor product.** $(\mathcal F\otimes\mathcal G)_\sigma=\mathcal F_\sigma\otimes\mathcal G_\sigma$ with restriction maps $\mathcal F_{\sigma,\sigma'}\otimes\mathcal G_{\sigma,\sigma'}$.
--   3. **External tensor product.** For sheaves $\mathcal F$ on $X$ and $\mathcal G$ on $Y$, $\mathcal F\boxtimes\mathcal G=p_X^*\mathcal F\otimes p_Y^*\mathcal G$ on $X\times Y$ (product order).
--
--   These are the coefficient systems of the sheaf codes.
--
--   **Formalization Note** A sheaf is the structure `PSheaf K X` (a functor from the poset to finite-dimensional $K$-spaces, stalks as types with module instances); the identity axiom is stated for every proof of $\sigma\le\sigma$.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definitions 2.6–2.9, p. 5

import Mathlib

namespace TransvCZAlmostGood

open TensorProduct

/-- A **sheaf** on a poset `P` (Li–Li–Liu, arXiv:2604.01874v2, Definition 2.6, p. 5): a functor from `P`
to finite-dimensional vector spaces over `K`. It assigns to each `σ` a space `F_σ = obj σ` and to each
`σ ≤ σ'` a linear map `F_{σ,σ'} = map h`, with `F_{σ,σ} = id` and `F_{σ,σ''} = F_{σ',σ''} ∘ F_{σ,σ'}`. -/
structure PSheaf (K : Type) [Field K] (P : Type) [Preorder P] where
  /-- The stalk `F_σ`. -/
  obj : P → Type
  [acg : ∀ p, AddCommGroup (obj p)]
  [mod : ∀ p, Module K (obj p)]
  [fin : ∀ p, FiniteDimensional K (obj p)]
  /-- The restriction map `F_{σ,σ'} : F_σ → F_{σ'}` for `σ ≤ σ'`. -/
  map : ∀ {a b : P}, a ≤ b → obj a →ₗ[K] obj b
  map_id : ∀ (a : P) (h : a ≤ a), map h = LinearMap.id
  map_comp : ∀ {a b c : P} (h₁ : a ≤ b) (h₂ : b ≤ c),
    map (h₁.trans h₂) = (map h₂).comp (map h₁)

attribute [instance] PSheaf.acg PSheaf.mod PSheaf.fin

variable {K : Type} [Field K]

/-- The **pullback sheaf** `f^* G` along an order-preserving map `f : X → Y` (Definition 2.7, p. 5):
`(f^*G)_σ = G_{f σ}` and `(f^*G)_{σ,σ'} = G_{f σ, f σ'}`. -/
def PSheaf.pullback {X Y : Type} [Preorder X] [Preorder Y] (f : X → Y) (hf : Monotone f)
    (G : PSheaf K Y) : PSheaf K X where
  obj x := G.obj (f x)
  map h := G.map (hf h)
  map_id _ _ := G.map_id _ _
  map_comp h₁ h₂ := G.map_comp (hf h₁) (hf h₂)

/-- The **tensor product** `F ⊗ G` of two sheaves on the same poset (Definition 2.8, p. 5):
`(F ⊗ G)_σ = F_σ ⊗ G_σ` and `(F ⊗ G)_{σ,σ'} = F_{σ,σ'} ⊗ G_{σ,σ'}`. -/
def PSheaf.tensor {X : Type} [Preorder X] (F G : PSheaf K X) : PSheaf K X where
  obj x := F.obj x ⊗[K] G.obj x
  map h := TensorProduct.map (F.map h) (G.map h)
  map_id a h := by
    rw [F.map_id a h, G.map_id a h]
    exact TensorProduct.map_id
  map_comp h₁ h₂ := by
    rw [F.map_comp h₁ h₂, G.map_comp h₁ h₂]
    exact TensorProduct.map_comp _ _ _ _

/-- The **external tensor product** `F ⊠ G := p_X^* F ⊗ p_Y^* G` on `X × Y` (Definition 2.9, p. 5),
with the product order on `X × Y`. -/
def PSheaf.extTensor {X Y : Type} [Preorder X] [Preorder Y] (F : PSheaf K X) (G : PSheaf K Y) :
    PSheaf K (X × Y) :=
  (F.pullback Prod.fst monotone_fst).tensor (G.pullback Prod.snd monotone_snd)

end TransvCZAlmostGood


