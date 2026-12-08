-- Prove2me | Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
-- name    : DeFinettiAnyDist_AlmostIID
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:22.442472+00:00
-- url     : https://prove2.me/theorems/1d4b8e00-ade4-50c0-992f-a55408d5a8e7
-- title:
--   Definition 1 — almost-iid states; the defect projections $\Pi^{(k)}_{\phi,j}$ and $P^{(k,r)}_\phi$
-- statement:
--   **Definition 1 (MSR almost-iid state).** For a pure state $|\phi\rangle\in\mathcal H$ and integers $0\le r\le k$ let
--   $$\mathcal V(\mathcal H^{\otimes k},|\phi\rangle^{\otimes k-r})=\{U^\pi(|\phi\rangle^{\otimes k-r}\otimes|\omega^{(r)}\rangle):\pi\in S_k,\ |\omega^{(r)}\rangle\in\mathcal H^{\otimes r}\}\qquad(22).$$
--   Let $\sigma_A\in\mathcal D(A)$. A state $\rho_{A^k}\in\mathcal D(A^k)$ is **$\binom kr$-almost-iid along $\sigma_A$** if there exist a purification $|\phi\rangle_{AE}$ of $\sigma_A$ (with a finite-dimensional $E$) and an extension $\rho_{A^kE^k}$ of $\rho_{A^k}$ (a state with $\operatorname{Tr}_{E^k}\rho_{A^kE^k}=\rho_{A^k}$) such that
--
--   1. $U^\pi_{(AE)^k}\rho_{A^kE^k}U^{\pi\dagger}_{(AE)^k}=\rho_{A^kE^k}$ for all $\pi\in S_k$;
--   2. $\operatorname{supp}\rho_{A^kE^k}\subseteq\operatorname{span}\mathcal V(\mathcal H_{AE}^{\otimes k},|\phi\rangle_{AE}^{\otimes(k-r)})$. (23)
--
--   The paper states the definition for $k\ge1$. Applied at $k=0$ it makes the unique zero-site state almost-iid, which is the boundary convention used for the results that allow $k=0$.
--
--   **Defect projections.** For $0\le j\le k$,
--   $$\Pi^{(k)}_{\phi,j}=\sum_{S\subseteq[k],|S|=j}|\phi\rangle\langle\phi|^{\otimes S^c}\otimes(\mathbb 1-|\phi\rangle\langle\phi|)^{\otimes S}\quad(25),\qquad P^{(k,r)}_\phi=\sum_{j=0}^r\Pi^{(k)}_{\phi,j}\quad(26).$$
--
--   **Formalization Note** $E=\mathbb C^e$ for some $e\in\mathbb N$. In $\mathcal V$ the vector $|\phi\rangle^{\otimes(k-r)}$ sits on the first $k-r$ sites and $|\omega\rangle$ on the remaining $k-(k-r)$ sites ($=r$ for $r\le k$, the only case used). "Support" is the range of the matrix as a linear map. The tensor factors of $\Pi^{(k)}_{\phi,j}$ are placed site by site ($\mathbb 1-\phi$ on $S$, $\phi$ on $S^c$).
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Definition 1 and Eqs. (22)-(26), pp. 11-12

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic

open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-!
# Almost-iid states (Definition 1) and the defect projections `Π^{(k)}_{φ,j}`, `P^{(k,r)}_φ`

arXiv:2609.40343v1, Section 3.1, pp. 11-12, Eqs. (22)-(26) and Definition 1.

* `𝒱(ℋ^{⊗k}, |φ⟩^{⊗(k-r)}) = {U^π(|φ⟩^{⊗(k-r)} ⊗ |ω^{(r)}⟩) : π ∈ S_k, |ω^{(r)}⟩ ∈ ℋ^{⊗r}}`
  (`almostSet`); `|φ⟩^{⊗(k-r)}` sits on the first `k - r` sites and `|ω⟩` on the remaining
  `k - (k - r)` sites, which is `r` sites whenever `r ≤ k` (the only case used).
* **Definition 1.** `ρ ∈ 𝒟(A^k)` is `(k r)`-almost-iid along `σ ∈ 𝒟(A)` if there are a purification
  `|φ⟩_{AE}` of `σ` (with a finite-dimensional `E = ℂ^e`) and an extension `ρ_{A^kE^k}` of `ρ`
  which is permutation invariant on `(AE)^{⊗k}` and supported in `span 𝒱((AE)^{⊗k}, |φ⟩^{⊗(k-r)})`.
* `Π^{(k)}_{φ,j} = Σ_{S ⊆ [k], |S| = j} |φ⟩⟨φ|^{⊗S^c} ⊗ (𝟙 - |φ⟩⟨φ|)^{⊗S}` (Eq. (25)) and
  `P^{(k,r)}_φ = Σ_{j=0}^{r} Π^{(k)}_{φ,j}` (Eq. (26)).
-/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `|φ⟩^{⊗(k-r)} ⊗ |ω⟩`: `|φ⟩` on each of the first `k - r` sites, `|ω⟩` on the remaining
`k - (k - r)` sites (`= r` sites when `r ≤ k`). -/
def phiTensorOmega (k r : ℕ) (φ : α → ℂ) (ω : (Fin (k - (k - r)) → α) → ℂ) :
    (Fin k → α) → ℂ :=
  vkronSites (Nat.sub_le k r) (vtpow (k - r) φ) ω

/-- The set `𝒱(ℋ^{⊗k}, |φ⟩^{⊗(k-r)})` of Eq. (22). -/
def almostSet (k r : ℕ) (φ : α → ℂ) : Set ((Fin k → α) → ℂ) :=
  {v | ∃ (π : Equiv.Perm (Fin k)) (ω : (Fin (k - (k - r)) → α) → ℂ),
      v = permMat π *ᵥ phiTensorOmega k r φ ω}

/-- The support (range) of an operator is contained in a subspace. -/
def SuppIn {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (V : Submodule ℂ (ι → ℂ)) :
    Prop :=
  LinearMap.range (Matrix.toLin' ρ) ≤ V

/-- **Definition 1** (MSR almost-iid state). `ρ ∈ 𝒟(A^k)` is `(k r)`-almost-iid along the
reference state `σ ∈ 𝒟(A)` if there exist a finite-dimensional purifying system `E = ℂ^e`, a
purification `|φ⟩_{AE}` of `σ` and an extension `ρ_{A^kE^k}` of `ρ` (a state on `(AE)^{⊗k}` with
`Tr_{E^k} ρ_{A^kE^k} = ρ`) such that (1) `U^π ρ_{A^kE^k} (U^π)† = ρ_{A^kE^k}` for all `π ∈ S_k`,
and (2) `supp ρ_{A^kE^k} ⊆ span 𝒱((AE)^{⊗k}, |φ⟩^{⊗(k-r)})`.

The paper states it for `k ≥ 1`; at `k = 0` this definition makes the unique zero-site state
almost-iid (declared boundary convention). -/
def IsAlmostIID (k r : ℕ) (σ : Matrix α α ℂ) (ρ : Matrix (Fin k → α) (Fin k → α) ℂ) : Prop :=
  ∃ (e : ℕ) (φ : α × Fin e → ℂ) (ρext : Matrix (Fin k → α × Fin e) (Fin k → α × Fin e) ℂ),
    IsUnitVec φ ∧ ptraceR (proj φ) = σ ∧
    IsState ρext ∧ ptraceSitesR ρext = ρ ∧
    IsPermInvariant ρext ∧
    SuppIn ρext (Submodule.span ℂ (almostSet k r φ))

/-- `Π^{(k)}_{φ,j} = Σ_{S ⊆ [k], |S| = j} |φ⟩⟨φ|^{⊗S^c} ⊗ (𝟙 - |φ⟩⟨φ|)^{⊗S}` (Eq. (25)). -/
def defectProj (k j : ℕ) (φ : α → ℂ) : Matrix (Fin k → α) (Fin k → α) ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
    Matrix.of fun i i' => ∏ t, (if t ∈ S then (1 - proj φ) (i t) (i' t) else proj φ (i t) (i' t))

/-- `P^{(k,r)}_φ = Σ_{j=0}^{r} Π^{(k)}_{φ,j}` (Eq. (26)). -/
def almostProj (k r : ℕ) (φ : α → ℂ) : Matrix (Fin k → α) (Fin k → α) ℂ :=
  ∑ j ∈ Finset.range (r + 1), defectProj k j φ

end DeFinettiAnyDist


