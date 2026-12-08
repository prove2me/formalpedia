-- Prove2me | Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
-- name    : ChoiAlmostIID_AlmostIID
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:52.715046+00:00
-- url     : https://prove2.me/theorems/49c32026-7cd1-5e6b-ad27-1f10bd4fd589
-- title:
--   Defect sets $\mathcal V$ and $\mathcal K$, MSR almost-iid states (Definition 1) and Choi-almost-iid channels (Definition 2)
-- statement:
--   * $\mathcal V(\mathcal H^{\otimes n},|\theta\rangle^{\otimes m})=\{U^\pi(|\theta\rangle^{\otimes m}\otimes|\omega\rangle):\pi\in S_n,\ |\omega\rangle\in\mathcal H^{\otimes(n-m)}\}$ (5).
--   * $\mathcal K(A^n\to C^n,V^{\otimes m})=\{U^\pi_{C^n}(V^{\otimes m}\otimes L)(U^\pi_{A^n})^\dagger:\pi\in S_n,\ L\in\mathcal L(A^{n-m},C^{n-m})\}$ (8).
--   * Definition 1: $\rho\in\mathcal D(C^n)$ is $(n\ r)$-almost-iid along $\sigma$, $\rho\in\mathcal S_n(\mathcal H_C,\sigma^{\otimes(n-r)})$, if there are a finite-dimensional $E$, a purification $|\theta\rangle_{CE}$ of $\sigma$ and an extension $\rho_{C^nE^n}$ (a state with $\mathrm{Tr}_{E^n}\rho_{C^nE^n}=\rho$) that is invariant under simultaneous permutations of the sites $C_iE_i$ and has support in $\operatorname{span}\mathcal V(\mathcal H_{CE}^{\otimes n},|\theta\rangle^{\otimes(n-r)})$.
--   * Definition 2: $\mathcal N\in\mathrm{CPTP}(A^n,B^n)$ is $(n\ r)$-Choi-almost-iid along $\Phi$ if $J(\mathcal N)$, regrouped as a state on $(BA')^{\otimes n}$, lies in $\mathcal S_n(\mathcal H_{BA'},J(\Phi)^{\otimes(n-r)})$.
--
--   **Formalization Note** The $n-m$ arbitrary sites are the last $k$ sites with $n=m+k$ (an existential $k$; the set is empty if $m>n$); since $\pi$ ranges over all of $S_n$ the placement is immaterial. The support of the PSD extension is its range.
-- source:
--   arXiv:2610.00442v1, Eq. (5), Definition 1, Definition 2, Eq. (8), pp. 6-7

import Mathlib
import Definitions.hex_03.hex_72.Def_ChoiAlmostIID_Systems

open Matrix
open scoped ComplexOrder

namespace ChoiAlmostIID

/-!
# Defect sets, MSR almost-iid states and Choi-almost-iid channels

Ye, Bergh, Datta, arXiv:2610.00442v1, Eq. (5) and Definition 1 (p. 6), Definition 2 (p. 6),
Eqs. (8)-(9) (pp. 6-7).

The `n` sites of `A^n` are split as the first `m` sites (carrying the reference factor) and the
last `k` sites (arbitrary), `n = m + k`, by `splitAt`; the defect sets range over all site
permutations `π ∈ S_n`, so the choice of which sites come first is immaterial.
-/

variable {a b c e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype e] [DecidableEq e]

/-- Eq. (5), p. 6: the generating set of the **vector defect subspace**,
`𝒱(ℋ^{⊗n}, |θ⟩^{⊗m}) = {U^π(|θ⟩^{⊗m} ⊗ |ω^{(n−m)}⟩) : π ∈ S_n, |ω^{(n−m)}⟩ ∈ ℋ^{⊗(n−m)}}`.
The `n − m` arbitrary sites are `Fin k` with `n = m + k` (empty when `m > n`). -/
def defectSet (n m : ℕ) (θ : c → ℂ) : Set ((Fin n → c) → ℂ) :=
  {v | ∃ (k : ℕ) (h : n = m + k) (π : Equiv.Perm (Fin n)) (ω : (Fin k → c) → ℂ),
    v = (permMat (c := c) π) *ᵥ (fun x => (∏ i, θ ((splitAt h c x).1 i)) * ω (splitAt h c x).2)}

/-- Eq. (8), p. 6: the generating set of the **operator defect subspace**,
`𝒦(A^n → C^n, V^{⊗m}) = {U^π_{C^n}(V^{⊗m} ⊗ L^{(n−m)})(U^π_{A^n})† : π ∈ S_n,
L^{(n−m)} ∈ ℒ(A^{n−m}, C^{n−m})}`. -/
def opDefectSet (n m : ℕ) (V : Matrix c a ℂ) : Set (Matrix (Fin n → c) (Fin n → a) ℂ) :=
  {K | ∃ (k : ℕ) (h : n = m + k) (π : Equiv.Perm (Fin n))
      (L : Matrix (Fin k → c) (Fin k → a) ℂ),
    K = (permMat (c := c) π) * (Matrix.of (fun y x =>
        (∏ i, V ((splitAt h c y).1 i) ((splitAt h a x).1 i)) *
          L (splitAt h c y).2 (splitAt h a x).2) : Matrix (Fin n → c) (Fin n → a) ℂ) *
      (permMat (c := a) π)ᴴ}

/-- Definition 1, p. 6 (**MSR almost-iid state** [18]): for `σ ∈ 𝒟(C)`, the state
`ρ ∈ 𝒟(C^n)` is an `(n r)`-almost-iid state along `σ`, i.e. `ρ ∈ 𝒮_n(ℋ_C, σ^{⊗(n−r)})`, if there
exist a (finite-dimensional) system `E`, a purification `|θ⟩_{CE}` of `σ` and an extension
`ρ_{C^nE^n}` of `ρ` (a state with `Tr_{E^n} ρ_{C^nE^n} = ρ`) such that
(i) `U^π_{(CE)^n} ρ_{C^nE^n} U^{π†}_{(CE)^n} = ρ_{C^nE^n}` for all `π ∈ S_n` (simultaneous
permutation of the composite sites `CᵢEᵢ`), and
(ii) `supp(ρ_{C^nE^n}) ⊆ span 𝒱(ℋ_{CE}^{⊗n}, |θ⟩^{⊗(n−r)})` (support = range of the PSD
operator). -/
def IsAlmostIIDState (n r : ℕ) (σ : Matrix c c ℂ) (ρ : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (θ : c × E → ℂ)
    (ρext : Matrix (Fin n → c × E) (Fin n → c × E) ℂ),
    IsUnitVec θ ∧ WildeQIT.partialTraceRight (ketBra θ θ) = σ ∧
    WildeQIT.IsDensityOperator ρext ∧ trEn ρext = ρ ∧
    (∀ π : Equiv.Perm (Fin n), permConj π ρext = ρext) ∧
    LinearMap.range (Matrix.toLin' ρext) ≤ Submodule.span ℂ (defectSet n (n - r) θ)

/-- Definition 2, p. 6 (**Choi-almost-iid channel**): `𝒩 ∈ CPTP(A^n, B^n)` is `(n r)`-Choi-almost-iid
along the reference channel `Φ` if `J(𝒩) ∈ 𝒮_n(ℋ_{BA'}, J(Φ)^{⊗(n−r)})`, where `J(𝒩)` is regarded
as a state on `(BA')^{⊗n}` by grouping `Bᵢ` with `A'ᵢ` (`choiSites`). -/
def IsChoiAlmostIID (n r : ℕ) (Φ : SupOp a b) (N : SupOp (Fin n → a) (Fin n → b)) : Prop :=
  IsCPTP N ∧ IsAlmostIIDState n r (choi Φ) (choiSites N)

end ChoiAlmostIID


