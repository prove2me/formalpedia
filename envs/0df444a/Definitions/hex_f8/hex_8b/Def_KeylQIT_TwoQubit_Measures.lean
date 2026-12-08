-- Prove2me | Definitions.hex_f8.hex_8b.Def_KeylQIT_TwoQubit_Measures
-- name    : KeylQIT_TwoQubit_Measures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:26.50982+00:00
-- url     : https://prove2.me/theorems/f88bbd25-386c-5a89-a277-bdd153e25f64
-- title:
--   Eqs. (5.3), (5.13), (5.14): reduced von Neumann entropy $E_{\mathrm{vN}}$, entanglement of formation $E_F$, relative entropy and relative entropy of entanglement $E_R$ (in bits)
-- statement:
--   For a bipartite system $H\otimes K$ of finite dimension and a unit vector $\psi\in H\otimes K$, the **reduced von Neumann entropy** is $E_{\mathrm{vN}}(\psi)=S(\mathrm{tr}_H|\psi\rangle\langle\psi|)$, with $S(\sigma)=-\mathrm{tr}(\sigma\log_2\sigma)$ (Eq. (5.3)). The **entanglement of formation** of a state $\rho$ is $E_F(\rho)=\inf\sum_j p_jE_{\mathrm{vN}}(\psi_j)$, the infimum over all finite decompositions $\rho=\sum_jp_j|\psi_j\rangle\langle\psi_j|$ into a convex sum of pure states (Eq. (5.13)). The **relative entropy** is $S(\rho|\sigma)=\mathrm{tr}(\rho\log_2\rho-\rho\log_2\sigma)$ when $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $+\infty$ otherwise, and the **relative entropy of entanglement** is $E_R(\rho)=\inf_{\sigma\in\mathcal D}S(\rho|\sigma)$ over all separable states $\sigma$ (Eq. (5.14)), valued in the extended reals. The **highest eigenvalue** of a hermitian matrix is the maximum of its spectrum.
--
--   **Formalization Note.** All logarithms are base 2: (5.3) prints $\ln$, but every formula of Sections 5.2–5.3 is in bits. Matrix functions use the continuous functional calculus with $0\log 0=0$. The value $+\infty$ of $S(\rho|\sigma)$ off the support condition is the standard convention, which the page leaves implicit.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Eq. (5.3), p. 62; Eqs. (5.13), (5.14), p. 66

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability

open scoped Matrix Kronecker ComplexOrder

namespace KeylQIT.TwoQubit

/-!
# Von Neumann entropy, reduced entropy `E_vN`, entanglement of formation `E_F`, relative entropy
# of entanglement `E_R`

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Eq. (5.3), p. 62;
Eqs. (5.13), (5.14), p. 66.

A bipartite system `H ⊗ K` (finite dimensional, `H` the first factor) is modelled by finite index
types `ι` (for `H`) and `κ` (for `K`); an operator on `H ⊗ K` is a complex matrix indexed by
`ι × κ`, a vector of `H ⊗ K` an element of `EuclideanSpace ℂ (ι × κ)`. A state is a density matrix
(`QAlgorithms.IsDensityMatrix`: positive semidefinite, trace one), `|ψ⟩⟨ψ|` is
`QAlgorithms.pureDensity ψ`, and `tr_H` (partial trace over the first factor) is
`QAlgorithms.traceLeft`.

**Logarithm base.** All logarithms are base 2 (`Real.logb 2`, or natural logarithm divided by
`Real.log 2`). The book prints `E_vN` with `ln` in (5.3) but uses base 2 in (5.14)–(5.16) and in
every formula of Sections 5.2–5.3 (`E_F = 1` for a Bell state, Figure 5.1).

Functions of a hermitian matrix are taken with Mathlib's continuous functional calculus `cfc`
(`f(A) = U diag(f(λ_i)) U*`); `Real.logb 2 0 = 0` and `Real.negMulLog 0 = 0` give the convention
`0 log 0 = 0`.
-/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Von Neumann entropy in bits, `S(σ) = −tr(σ log₂ σ) = Σ_i −λ_i log₂ λ_i` over the eigenvalues
`λ_i` of the density matrix `σ` (with `0 log 0 = 0`). -/
noncomputable def vonNeumannEntropy (σ : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.negMulLog σ).trace.re / Real.log 2

/-- **Reduced von Neumann entropy** of a pure state, Eq. (5.3), p. 62:
`E_vN(ψ) = −tr(tr_H |ψ⟩⟨ψ| log₂ tr_H |ψ⟩⟨ψ|)`, the entropy of the restriction of `|ψ⟩⟨ψ|` to the
second factor `K` (partial trace over the first factor `H`). Base 2 (see the module note). -/
noncomputable def reducedEntropy (ψ : EuclideanSpace ℂ (ι × κ)) : ℝ :=
  vonNeumannEntropy (QAlgorithms.traceLeft (QAlgorithms.pureDensity ψ))

/-- The set of average reduced entropies `Σ_j p_j E_vN(ψ_j)` over all finite decompositions
`ρ = Σ_j p_j |ψ_j⟩⟨ψ_j|` of `ρ` into a convex combination (`p_j ≥ 0`, `Σ_j p_j = 1`) of pure
states (unit vectors `ψ_j`). -/
def formationValues (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Set ℝ :=
  {e | ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → EuclideanSpace ℂ (ι × κ)),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ (∀ j, ‖ψ j‖ = 1) ∧
      ρ = ∑ j, (p j : ℂ) • QAlgorithms.pureDensity (ψ j) ∧
      e = ∑ j, p j * reducedEntropy (ψ j)}

/-- **Entanglement of formation**, Eq. (5.13), p. 66:
`E_F(ρ) = inf_{ρ = Σ_j p_j |ψ_j⟩⟨ψ_j|} Σ_j p_j E_vN(|ψ_j⟩⟨ψ_j|)`, the infimum over all
decompositions of `ρ` into a convex sum of pure states.

For a density matrix `ρ` the set `formationValues ρ` is nonempty (spectral decomposition) and
bounded below by `0` (`E_vN ≥ 0`), so the real `sInf` is the book's infimum; attainment is not
assumed. -/
noncomputable def entanglementOfFormation (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  sInf (formationValues ρ)

open Classical in
/-- **Relative entropy** in bits, Eq. (5.14), p. 66: `S(ρ|σ) = tr(ρ log₂ ρ − ρ log₂ σ)` when the
support of `ρ` lies in the support of `σ` (`ker σ ⊆ ker ρ`), and `+∞` otherwise (the standard
convention; on its support `log₂ σ` is the matrix logarithm, and `log₂ 0` is set to `0` on the
kernel of `σ`, where `ρ` vanishes). Valued in `EReal`. -/
noncomputable def relativeEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : EReal :=
  if ∀ v : ι → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0 then
    (((ρ * cfc (Real.logb 2) ρ - ρ * cfc (Real.logb 2) σ).trace.re : ℝ) : EReal)
  else ⊤

/-- **Relative entropy of entanglement**, Eq. (5.14), p. 66: `E_R(ρ) = inf_{σ ∈ D} S(ρ|σ)`, the
infimum over all separable states `σ` (`QAlgorithms.Entanglement.IsSeparableDensity`,
Definition 2.2.5), in `EReal`. -/
noncomputable def relEntropyOfEntanglement [Nonempty ι] [Nonempty κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : EReal :=
  ⨅ σ : {σ : Matrix (ι × κ) (ι × κ) ℂ // QAlgorithms.Entanglement.IsSeparableDensity σ},
    relativeEntropy ρ σ.1

/-- The highest eigenvalue of a hermitian matrix `A`: the supremum of its (finite, nonempty for a
nonzero space) real spectrum. -/
noncomputable def highestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  sSup (spectrum ℝ A)

/-- Sanity check: `E_vN` is the entropy of `tr_H |ψ⟩⟨ψ|`. -/
example (ψ : EuclideanSpace ℂ (ι × κ)) :
    reducedEntropy ψ = vonNeumannEntropy (QAlgorithms.traceLeft (QAlgorithms.pureDensity ψ)) :=
  rfl

end KeylQIT.TwoQubit


