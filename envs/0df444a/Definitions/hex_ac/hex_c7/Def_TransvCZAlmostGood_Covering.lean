-- Prove2me | Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering
-- name    : TransvCZAlmostGood_Covering
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:32.345588+00:00
-- url     : https://prove2.me/theorems/acc71c21-cb32-5231-bd69-1dde7cc53e03
-- title:
--   Covering maps of cell posets, projection and transfer
-- statement:
--   A **covering map** of cell posets is an order-preserving surjection $P:\tilde X\to X$ such that for every $\sigma\in X$
--   $$P^{-1}(X_{\le\sigma})=\bigsqcup_{\tilde\sigma\in P^{-1}(\sigma)}\tilde X_{\le\tilde\sigma}$$
--   (every cell over $X_{\le\sigma}$ lies below exactly one lift of $\sigma$) and every restriction $P:\tilde X_{\le\tilde\sigma}\to X_{\le P(\tilde\sigma)}$ is an isomorphism of posets; $\tilde X$ carries the cell structure induced through $P$.
--
--   The **projection** $P_\#(\tilde\sigma)=P(\tilde\sigma)$ and the **transfer** $T_\#(\sigma)=\sum_{\tilde\sigma\in P^{-1}(\sigma)}\tilde\sigma$ act on scalar chains; for a sheaf $\mathcal F$ on $X$ the cochain pullback is $(P^\#\alpha)(\tilde\sigma)=\alpha(P\tilde\sigma)$ and the sheaf-valued transfer is $T_\#(x(\sigma)\cdot\sigma)=\sum_{\tilde\sigma\in P^{-1}(\sigma)}x(\sigma)\cdot\tilde\sigma$, both with values in the pullback sheaf $P^*\mathcal F$. Approximate inverses $A_{\operatorname{sd}X,\#}$ and $A_{\operatorname{sd}\tilde X,\#}$ are **compatible** if
--   $$P_\#A_{\operatorname{sd}\tilde X,\#}=A_{\operatorname{sd}X,\#}(\operatorname{sd}P)_\#,\qquad A_{\operatorname{sd}\tilde X,\#}T_{\operatorname{sd}X,\#}=T_{X,\#}A_{\operatorname{sd}X,\#}.$$
--
--   **Formalization Note** The covering is defined by the poset characterisation (5.3)–(5.4), which the paper derives from the topological Definition 5.1 for finite cell posets with the Alexandrov topology; $P$ preserves dimension.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definition 5.1, eqs. (5.3)–(5.4), (5.9)–(5.12), (5.16), (5.35)–(5.38), pp. 32–36

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

namespace TransvCZAlmostGood

open Classical

variable {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
  [PartialOrder X] [Fintype X] [CellPoset X]

/-- A **covering map of cell posets** (Definition 5.1 and eqs. (5.3)–(5.4), Li–Li–Liu,
arXiv:2604.01874v2, p. 32–33): an order-preserving surjection `P : X̃ → X` such that for every
`σ ∈ X`, `P^{-1}(X_{≤σ}) = ⨆_{σ̃ ∈ P^{-1}(σ)} X̃_{≤σ̃}` (a disjoint union: every cell over `X_{≤σ}` lies
below exactly one lift of `σ`) and every restriction `P : X̃_{≤σ̃} → X_{≤P(σ̃)}` is an isomorphism of
posets. The cell structure of `X̃` is the one induced through `P` (p. 33), so `P` preserves
dimension. -/
structure IsCovering (P : Xt → X) : Prop where
  mono : Monotone P
  surj : Function.Surjective P
  dim_eq : ∀ a, dim (P a) = dim a
  lift_unique : ∀ (σ : X) (b : Xt), P b ≤ σ → ∃! a, P a = σ ∧ b ≤ a
  reflect : ∀ a b c : Xt, b ≤ a → c ≤ a → P b ≤ P c → b ≤ c
  lift_below : ∀ (a : Xt) (τ : X), τ ≤ P a → ∃ b, b ≤ a ∧ P b = τ

/-- An **`ℓ`-sheeted** covering (Definition 5.1, p. 32): every cell of `X` has exactly `ℓ` lifts,
`|P^{-1}(σ)| = ℓ`. -/
def IsSheeted (P : Xt → X) (ℓ : ℕ) : Prop :=
  ∀ σ : X, (Finset.univ.filter (fun a => P a = σ)).card = ℓ

/-- The **projection** `P_# : C_•(X̃; K) → C_•(X; K)`, `P_#(σ̃) = P(σ̃)` (eqs. (5.9)–(5.10)); defined
for any map of cells. -/
noncomputable def pushChain (K : Type) [Field K] {Y Z : Type} [Fintype Y] (f : Y → Z) :
    (Y → K) →ₗ[K] (Z → K) :=
  LinearMap.pi fun σ => ∑ b ∈ Finset.univ.filter (fun b => f b = σ), LinearMap.proj b

/-- The **transfer map** `T_# : C_•(X; K) → C_•(X̃; K)`, `T_#(σ) = Σ_{σ̃ ∈ P^{-1}(σ)} σ̃`
(eqs. (5.11)–(5.12)); in coordinates `(T_# x)(σ̃) = x(P σ̃)`. -/
noncomputable def transferChain (K : Type) [Field K] {Y Z : Type} (f : Y → Z) :
    (Z → K) →ₗ[K] (Y → K) :=
  LinearMap.pi fun b => LinearMap.proj (f b)

variable {K : Type} [Field K]

/-- The sheaf-valued cochain pullback `P^# : C^•(X, F) → C^•(X̃, P^*F)`, `(P^#α)(σ̃) = α(P σ̃)`,
the dual of the sheaf-valued projection `P_#` of eq. (5.36). -/
noncomputable def pullCochain (P : Xt → X) (hP : Monotone P) (F : PSheaf K X) :
    Cochain F →ₗ[K] Cochain (F.pullback P hP) :=
  LinearMap.pi fun b => (LinearMap.proj (P b) : Cochain F →ₗ[K] F.obj (P b))

/-- The sheaf-valued transfer map on chains `T_# : C_•(X, F) → C_•(X̃, P^*F)` (eqs. (5.37)–(5.38)):
`T_#(x(σ)·σ) = Σ_{σ̃ ∈ P^{-1}(σ)} x(σ)·σ̃`. -/
noncomputable def transferSheafChain (P : Xt → X) (hP : Monotone P) (F : PSheaf K X) :
    Chain F →ₗ[K] Chain (F.pullback P hP) :=
  LinearMap.pi fun b => (LinearMap.proj (P b) : Chain F →ₗ[K] Module.Dual K (F.obj (P b)))

/-- Approximate inverses `A_{sd X,#}` and `A_{sd X̃,#}` **compatible with the covering and transfer
maps** (eq. (5.16)): `P_# A_{sd X̃,#} = A_{sd X,#} (sd P)_#` and
`A_{sd X̃,#} T_{sd X,#} = T_{X,#} A_{sd X,#}`. -/
def CompatibleApprox (P : Xt → X) (hP : Monotone P) (A : (SD X → K) →ₗ[K] (X → K))
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) : Prop :=
  pushChain K P ∘ₗ At = A ∘ₗ pushChain K (sdMap P hP) ∧
    At ∘ₗ transferChain K (sdMap P hP) = transferChain K P ∘ₗ A

end TransvCZAlmostGood


