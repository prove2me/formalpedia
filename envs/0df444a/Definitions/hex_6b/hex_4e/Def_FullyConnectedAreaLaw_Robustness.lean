-- Prove2me | Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness
-- name    : FullyConnectedAreaLaw_Robustness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:14.690482+00:00
-- url     : https://prove2.me/theorems/6b4e6b2f-66a0-5f19-97ed-696fa7226fc7
-- title:
--   Robustness under local unitaries δ_Rob (Definition 1), dominant single-site Schmidt vectors, λ₀ and |ϕ₀⟩
-- statement:
--   1. (Definition 1) For a site $i$ and a unitary $u_i$ on site $i$ with $u_i\rho_iu_i^\dagger=\rho_i$ (S.13), the energy shift is $|\langle\Omega|u_i^\dagger Hu_i|\Omega\rangle-\langle\Omega|H|\Omega\rangle|$ (S.14). $\delta$ is robust at $i$ if it bounds every such shift; $\delta_{\rm Rob}$ is the supremum of all shifts over all sites and all such $u_i$ (the smallest constant bounding them all).
--   2. $e$ is a dominant vector of $\rho_i$: a unit vector with $\langle v,\rho_iv\rangle\le\langle e,\rho_ie\rangle\|v\|^2$ for all $v$, i.e. an eigenvector for the largest eigenvalue $\lambda_0^2$ (the Schmidt vector $|0\rangle_i$ of largest coefficient, footnote *1).
--   3. $\lambda_0=\langle0|\rho_i|0\rangle^{1/2}$ and $|\phi_0\rangle_{i^c}=(\langle0|_i\otimes1)|\Omega\rangle/\lambda_0$, so $P_i|\Omega\rangle=\lambda_0|0\rangle_i|\phi_0\rangle_{i^c}$ (Eqs. (S.15), (S.170)).
--
--   **Formalization Note** $\delta_{\rm Rob}$ is taken uniformly over sites, as Theorem 1 bounds it and Lemma 3, Proposition 4 and Theorem 2 use it at every site. The set of shifts is nonempty ($u_i=1$) and bounded by $2\|H\|$, so the supremum is the least bound.
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Definition 1, Eqs. (S.13)-(S.14), SI p. 2 (PDF 13); Eq. (S.15), SI p. 3 (PDF 14); footnote *1, SI p. 7 (PDF 18); Eq. (S.170), SI p. 19 (PDF 30)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# Robustness under local unitaries (Definition 1) and the dominant single-site Schmidt vector

D. Kim and T. Kuwahara, arXiv:2411.02140v3, Definition 1, Eqs. (S.13)-(S.14), SI p. 2 (PDF 13);
Proposition 1, Eq. (S.15), SI p. 3 (PDF 14); footnote *1 and Eq. (S.65), SI p. 7 (PDF 18);
Lemma 3 and Eq. (S.170), SI pp. 16, 19 (PDF 27, 30).

**Formalization Note.** `δ_Rob` is the smallest nonnegative constant bounding
`|⟨Ω|u_i† H u_i|Ω⟩ − ⟨Ω|H|Ω⟩|` over all sites `i` and all unitaries `u_i` on site `i` with
`u_i ρ_i u_i† = ρ_i`; it is the supremum of these values (the set is nonempty for `n ≥ 1`, since
`u_i = 1` is admissible, and bounded by `2‖H‖`). The per-site predicate `IsRobustAt` says that a
given `δ` bounds these values at one site. The dominant Schmidt vector `|0⟩_i` at site `i` is a
unit vector `e ∈ ℂ^d` maximizing `⟨e, ρ_i e⟩`, i.e. an eigenvector of `ρ_i` for its largest
eigenvalue `λ₀²`; the largest Schmidt coefficient is `λ₀ = ⟨e, ρ_i e⟩^{1/2}`, and
`|ϕ₀⟩_{i^c} = (⟨0|_i ⊗ 1)|Ω⟩ / λ₀`, so that `P_i|Ω⟩ = λ₀ |0⟩_i ⊗ |ϕ₀⟩_{i^c}`.
-/

open Classical

/-- The local-unitary energy shift `|⟨Ω|u_i† H u_i|Ω⟩ − ⟨Ω|H|Ω⟩|` (Eq. (S.14)). -/
def energyShift {n d : ℕ} (H : Op n d) (Ω : Vec n d) (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) :
    ℝ :=
  ‖expect (star (siteOp i u) * H * siteOp i u) Ω - expect H Ω‖

/-- `δ` bounds the energy shift of every unitary `u_i` on site `i` that leaves `ρ_i` invariant,
`u_i ρ_i u_i† = ρ_i` (Eqs. (S.13)-(S.14), at one site). -/
def IsRobustAt {n d : ℕ} (H : Op n d) (Ω : Vec n d) (i : Fin n) (δ : ℝ) : Prop :=
  ∀ u ∈ Matrix.unitaryGroup (Fin d) ℂ,
    u * siteState Ω i * star u = siteState Ω i → energyShift H Ω i u ≤ δ

/-- The robustness parameter `δ_Rob` (Definition 1): the supremum, over all sites `i` and all
unitaries `u_i` on site `i` with `u_i ρ_i u_i† = ρ_i`, of `|⟨Ω|u_i† H u_i|Ω⟩ − ⟨Ω|H|Ω⟩|`. -/
def deltaRob {n d : ℕ} (H : Op n d) (Ω : Vec n d) : ℝ :=
  sSup {δ : ℝ | ∃ i : Fin n, ∃ u ∈ Matrix.unitaryGroup (Fin d) ℂ,
    u * siteState Ω i * star u = siteState Ω i ∧ δ = energyShift H Ω i u}

/-- `e` is a dominant vector of the Hermitian matrix `ρ`: a unit vector with
`⟨v, ρ v⟩ ≤ ⟨e, ρ e⟩ ‖v‖²` for every `v` (an eigenvector for the largest eigenvalue). -/
def IsDominantVec {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (e : Fin d → ℂ) : Prop :=
  vnorm e = 1 ∧ ∀ v : Fin d → ℂ, (expect ρ v).re ≤ (expect ρ e).re * vnorm v ^ 2

/-- Every `e i` is a dominant Schmidt vector of `Ω` at site `i` (the mean-field state `|0⟩_i` of
footnote *1, SI p. 7): a top eigenvector of `ρ_i`. -/
def IsMeanField {n d : ℕ} (Ω : Vec n d) (e : Fin n → Fin d → ℂ) : Prop :=
  ∀ i : Fin n, IsDominantVec (siteState Ω i) (e i)

/-- The largest single-site Schmidt coefficient `λ₀ = ⟨0|ρ_i|0⟩^{1/2}` at site `i`. -/
def lambda0 {n d : ℕ} (Ω : Vec n d) (e : Fin n → Fin d → ℂ) (i : Fin n) : ℝ :=
  Real.sqrt (expect (siteState Ω i) (e i)).re

/-- The normalized Schmidt partner `|ϕ₀⟩_{i^c} = (⟨0|_i ⊗ 1)|Ω⟩ / λ₀` of `|0⟩_i` (Eq. (S.15)). -/
def phi0 {n d : ℕ} (Ω : Vec n d) (e : Fin n → Fin d → ℂ) (i : Fin n) :
    ({j : Fin n // j ≠ i} → Fin d) → ℂ :=
  fun b => (1 / (lambda0 Ω e i : ℂ)) * ∑ s : Fin d, star (e i s) * Ω (glue1 i s b)

end FullyConnectedAreaLaw


