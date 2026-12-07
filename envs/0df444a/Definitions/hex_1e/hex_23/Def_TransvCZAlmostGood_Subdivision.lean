-- Prove2me | Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision
-- name    : TransvCZAlmostGood_Subdivision
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:41.760459+00:00
-- url     : https://prove2.me/theorems/1e235315-fdb6-5add-8e9d-d27d02964afe
-- title:
--   Barycentric subdivision, approximate inverses, and cup/cap products on cell complexes
-- statement:
--   For a cell poset $X$, the **barycentric subdivision** $\operatorname{sd}X$ has the cells of $X$ as vertices and the chains $\sigma_0<\dots<\sigma_k$ as $k$-simplices. The **carrier map** $s:\operatorname{sd}X\to X$ sends $[\sigma_0,\dots,\sigma_k]$ to $\sigma_k$; for order-preserving $f$, $\operatorname{sd}f[\sigma_0,\dots,\sigma_k]=[f(\sigma_0),\dots,f(\sigma_k)]$.
--
--   The **subdivision map** $S_\#:C_\bullet(X;K)\to C_\bullet(\operatorname{sd}X;K)$ is $S_\#(\sigma)=\sum_{\sigma_0<\dots<\sigma_{k-1}<\sigma}[\sigma_0,\dots,\sigma_{k-1},\sigma]$ for a $k$-cell $\sigma$. An **approximate inverse** is a chain map $A_\#:C_\bullet(\operatorname{sd}X;K)\to C_\bullet(X;K)$ with $A_\#(\rho)\in C_{\dim\rho}(X_{\le s(\rho)};K)$ for every $\rho$ (carrier condition) and $A_\#S_\#=\mathrm{id}$; write $A_\#(\rho)=\sum_\sigma A_{\rho,\sigma}\sigma$.
--
--   For a sheaf $\mathcal F$ on $X$ the sheaf-valued maps are $S_\#(x(\sigma)\cdot\sigma)=\sum x(\sigma)\cdot[\sigma_0,\dots,\sigma_{k-1},\sigma]$ and
--   $$A_\#(\tilde x(\rho)\cdot\rho)=\sum_{\sigma}\mathcal F^T_{\sigma,s(\rho)}\tilde x(\rho)\,A_{\rho,\sigma}\cdot\sigma$$
--   on $C_\bullet(\operatorname{sd}X,s^*\mathcal F)$, with duals $S^\#$, $A^\#$ on cochains. On a cell complex the **cup and cap products** are
--   $$\alpha\smile\beta:=S^\#(A^\#\alpha\smile A^\#\beta),\qquad \alpha\frown x:=A_\#(A^\#\alpha\frown S_\#x),$$
--   using the simplicial products on $\operatorname{sd}X$.
--
--   **Formalization Note** $s([\sigma_0,\dots,\sigma_k])$ is the largest element of the chain. A scalar chain is a function $X\to K$; the approximate inverse is a linear map with the three properties of Definition 3.10.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definitions 3.5–3.6, 3.8, 3.10, 3.13, eqs. (3.15)–(3.21), (3.46), (3.49)–(3.52), (3.56)–(3.57), pp. 11–16

import Mathlib
import Definitions.hex_0d.hex_86.Def_TransvCZAlmostGood_Simplicial

namespace TransvCZAlmostGood

open Classical TensorProduct

variable {X : Type} [PartialOrder X]

/-- The **barycentric subdivision** `sd X` of a cell poset (Definition 3.5, Li–Li–Liu,
arXiv:2604.01874v2, p. 11): the simplicial complex whose vertices are the cells of `X` and whose
`k`-simplices `[σ_0, …, σ_k]` are the strictly increasing chains `σ_0 < ⋯ < σ_k` of cells. -/
def sdOSC (X : Type) [PartialOrder X] : OSC X where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (s : Set X)}
  nonempty _ h := h.1
  chain _ h := h.2
  down _ h t ht hne := ⟨hne, h.2.mono (by exact_mod_cast ht)⟩

/-- The cells of `sd X` (its simplices), ordered by inclusion. -/
abbrev SD (X : Type) [PartialOrder X] : Type := (sdOSC X).Simp

theorem exists_top_of_chain (s : Finset X) (hne : s.Nonempty) (hc : IsChain (· ≤ ·) (s : Set X)) :
    ∃ v ∈ s, ∀ w ∈ s, w ≤ v := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      exact ⟨a, by simp, by simp⟩
    · have hc' : IsChain (· ≤ ·) (s : Set X) := hc.mono (by simp)
      obtain ⟨v, hv, hmax⟩ := ih h hc'
      rcases hc.total (x := a) (y := v) (by simp) (by simp [hv]) with hav | hva
      · exact ⟨v, by simp [hv], by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact hav
          · exact hmax w hw⟩
      · exact ⟨a, by simp, by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact le_rfl
          · exact (hmax w hw).trans hva⟩

/-- The **carrier map** `s : sd X → X`, `s([σ_0, …, σ_k]) = σ_k` (Definition 3.6, eq. (3.18)): the
largest cell of the chain. -/
noncomputable def carrier (ρ : SD X) : X :=
  Classical.choose (exists_top_of_chain ρ.1 ρ.2.1 ρ.2.2)

theorem carrier_mem (ρ : SD X) : carrier ρ ∈ ρ.1 :=
  (Classical.choose_spec (exists_top_of_chain ρ.1 ρ.2.1 ρ.2.2)).1

theorem le_carrier (ρ : SD X) {v : X} (hv : v ∈ ρ.1) : v ≤ carrier ρ :=
  (Classical.choose_spec (exists_top_of_chain ρ.1 ρ.2.1 ρ.2.2)).2 v hv

theorem carrier_monotone : Monotone (carrier : SD X → X) := fun _ ρ' h =>
  le_carrier ρ' (h (carrier_mem _))

/-- `sd f : sd X → sd Y` for an order-preserving `f` (eq. (3.17)):
`[σ_0, …, σ_k] ↦ [f(σ_0), …, f(σ_k)]`. -/
noncomputable def sdMap {Y : Type} [PartialOrder Y] (f : X → Y) (hf : Monotone f) (ρ : SD X) :
    SD Y :=
  ⟨ρ.1.image f, ρ.2.1.image f, by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    by_cases h : a' = b'
    · subst h
      exact absurd rfl hab
    · rcases ρ.2.2 ha' hb' h with h1 | h1
      · exact Or.inl (hf h1)
      · exact Or.inr (hf h1)⟩

variable [Fintype X] [CellPoset X] {K : Type} [Field K]

/-- The (scalar) **subdivision map** `S_# : C_•(X; K) → C_•(sd X; K)` (Definition 3.8, eq. (3.21)):
`S_#(σ) = Σ_{σ_0 < ⋯ < σ_{k-1} < σ} [σ_0, …, σ_{k-1}, σ]` for a `k`-cell `σ`, i.e. the coefficient of
`ρ ∈ sd X` in `S_# x` is `x(s(ρ))` when `dim ρ = dim s(ρ)` and `0` otherwise. -/
noncomputable def subdivMap (K : Type) [Field K] (X : Type) [PartialOrder X] [Fintype X]
    [CellPoset X] : (X → K) →ₗ[K] (SD X → K) where
  toFun x ρ := if dim ρ = dim (carrier ρ) then x (carrier ρ) else 0
  map_add' x y := by
    funext ρ
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext ρ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- An **approximate inverse** of the subdivision map (Definition 3.10, p. 12): a chain map
`A_# : C_•(sd X; K) → C_•(X; K)` with
1. the carrier condition: `A_#(ρ) ∈ C_{dim ρ}(X_{≤ s(ρ)}; K)` for every `ρ ∈ sd X`;
2. the left inverse condition `A_# S_# = id`. -/
structure IsApproxInverse (A : (SD X → K) →ₗ[K] (X → K)) : Prop where
  chain_map : bdry K ∘ₗ A = A ∘ₗ bdry K
  carrier_cond : ∀ (ρ : SD X) (σ : X), A (Pi.single ρ 1) σ ≠ 0 → σ ≤ carrier ρ ∧ dim σ = dim ρ
  left_inv : A ∘ₗ subdivMap K X = LinearMap.id

/-- The matrix coefficient `A_{ρ,σ}` of `A_#` (eq. (3.46)): `A_#(ρ) = Σ_σ A_{ρ,σ} σ`. -/
noncomputable def Acoef (A : (SD X → K) →ₗ[K] (X → K)) (ρ : SD X) (σ : X) : K :=
  A (Pi.single ρ 1) σ

/-- The pullback `s^*F` of a sheaf on `X` to `sd X` along the carrier map. -/
noncomputable def sdSheaf (F : PSheaf K X) : PSheaf K (SD X) := F.pullback carrier carrier_monotone

/-- The sheaf-valued subdivision map on chains `S_# : C_•(X, F) → C_•(sd X, s^*F)` (eq. (3.50)):
`S_#(x(σ)·σ) = Σ_{σ_0 < ⋯ < σ_{k-1} < σ} x(σ)·[σ_0, …, σ_{k-1}, σ]`. -/
noncomputable def sheafSubdiv (F : PSheaf K X) : Chain F →ₗ[K] Chain (sdSheaf F) :=
  LinearMap.pi fun ρ =>
    if dim ρ = dim (carrier ρ) then
      (LinearMap.proj (carrier ρ) : Chain F →ₗ[K] Module.Dual K (F.obj (carrier ρ)))
    else 0

/-- The sheaf-valued approximate inverse on chains `A_# : C_•(sd X, s^*F) → C_•(X, F)` (eq. (3.52)):
`A_#(x̃(ρ)·ρ) = Σ_{σ} F^T_{σ, s(ρ)} x̃(ρ) A_{ρ,σ} · σ` (only `σ ≤ s(ρ)` occur, by the carrier
condition). -/
noncomputable def sheafApprox (A : (SD X → K) →ₗ[K] (X → K)) (F : PSheaf K X) :
    Chain (sdSheaf F) →ₗ[K] Chain F :=
  LinearMap.pi fun σ => ∑ ρ : SD X,
    if h : σ ≤ carrier ρ then
      Acoef A ρ σ • ((F.map h).dualMap ∘ₗ
        (LinearMap.proj ρ : Chain (sdSheaf F) →ₗ[K] Module.Dual K (F.obj (carrier ρ))))
    else 0

/-- The cochain map `S^# : C^•(sd X, s^*F) → C^•(X, F)`, the dual of `S_#`:
`(S^#γ)(σ) = Σ_{ρ : s(ρ) = σ, dim ρ = dim σ} γ(ρ)`. -/
noncomputable def sheafSubdivCo (F : PSheaf K X) : Cochain (sdSheaf F) →ₗ[K] Cochain F :=
  LinearMap.pi fun σ => ∑ ρ : SD X,
    if h : carrier ρ = σ ∧ dim ρ = dim σ then
      F.map (le_of_eq h.1) ∘ₗ (LinearMap.proj ρ : Cochain (sdSheaf F) →ₗ[K] F.obj (carrier ρ))
    else 0

/-- The cochain map `A^# : C^•(X, F) → C^•(sd X, s^*F)`, the dual of the sheaf-valued `A_#`:
`(A^#α)(ρ) = Σ_{σ ≤ s(ρ)} A_{ρ,σ} F_{σ, s(ρ)}(α(σ))`. -/
noncomputable def sheafApproxCo (A : (SD X → K) →ₗ[K] (X → K)) (F : PSheaf K X) :
    Cochain F →ₗ[K] Cochain (sdSheaf F) :=
  LinearMap.pi fun ρ => ∑ σ : X,
    if h : σ ≤ carrier ρ then
      Acoef A ρ σ • (F.map h ∘ₗ (LinearMap.proj σ : Cochain F →ₗ[K] F.obj σ))
    else 0

/-- The **cup product on a cell complex** (Definition 3.13, diagram (3.56)):
`α ⌣ β := S^#(A^#α ⌣ A^#β)` for `α ∈ C^p(X, F)`, `β ∈ C^q(X, G)`, where the middle `⌣` is the
simplicial cup product on `sd X` with the sheaves `s^*F`, `s^*G`
(`s^*F ⊗ s^*G = s^*(F ⊗ G)`). -/
noncomputable def cellCup (A : (SD X → K) →ₗ[K] (X → K)) (p q : ℕ) (F G : PSheaf K X)
    (α : Cochain F) (β : Cochain G) : Cochain (F.tensor G) :=
  sheafSubdivCo (F.tensor G)
    (simpCup (sdOSC X) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α) (sheafApproxCo A G β))

/-- The **cap product on a cell complex** (Definition 3.13, diagram (3.57)):
`α ⌢ x := A_#(A^#α ⌢ S_#x)` for `α ∈ C^p(X, F)`, `x ∈ C_{p+q}(X, F ⊗ G)`. -/
noncomputable def cellCap (A : (SD X → K) →ₗ[K] (X → K)) (p q : ℕ) (F G : PSheaf K X)
    (α : Cochain F) (x : Chain (F.tensor G)) : Chain G :=
  sheafApprox A G
    (simpCap (sdOSC X) p q (sdSheaf F) (sdSheaf G) (sheafApproxCo A F α)
      (sheafSubdiv (F.tensor G) x))

end TransvCZAlmostGood


