-- Prove2me | Definitions.hex_46.hex_2c.Def_BulkSpectralGap_FiniteVolume
-- name    : BulkSpectralGap_FiniteVolume
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:11.586328+00:00
-- url     : https://prove2.me/theorems/462cae69-610c-572c-a5fb-41d2cabdf829
-- title:
--   Finite-volume gap notions under open boundary conditions (Definitions 5.1, 5.2, 5.5)
-- statement:
--   Finite-volume spectral gaps (Section 5.1). Under open boundary conditions the Hamiltonian on $\Lambda(L)$ is $H^{\Lambda(L)}_{\mathrm{OBC}}=H_{\Lambda(L)}$ (Definition 5.1); $\lambda_0$ is its least eigenvalue.
--
--   1. **Non-degenerate uniform gap of at least $\gamma$** (Definition 5.2): there is $L_0$ such that for all $L>L_0$ the eigenvalue $\lambda_0$ is non-degenerate and
--   $$\operatorname{Spec}(H^{\Lambda(L)})\cap\big(\lambda_0,\lambda_0+\gamma\big)=\emptyset\quad\text{(S148)}.$$
--   The system is non-degenerate uniformly gapped if this holds for some $\gamma>0$.
--   2. **Strongly gapless** (Definition 5.5): there is $c>0$ such that for every $\varepsilon>0$ there is $L_0$ with: for all $L>L_0$, every point of $[\lambda_0,\lambda_0+c]$ lies within $\varepsilon$ of an eigenvalue of $H^{\Lambda(L)}$ (S150).
--
--   These are the two sides of the promise (S156) of [CPW15] used in Proposition 5.8.
--
--   **Formalization Note** The spectrum of the finite-volume Hamiltonian is its set of eigenvalues; non-degeneracy means that the eigenspace of $\lambda_0$ has dimension one.
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Section 5.1, Definitions 5.1, 5.2 (Eq. (S148)), 5.5 (Eq. (S150)), pp. 45-46

import Mathlib
import Definitions.hex_bf.hex_a8.Def_BulkSpectralGap_QuasiLocal

open Matrix

noncomputable section

namespace BulkSpectralGap

/-!
# Finite-volume gap notions under open boundary conditions

arXiv:2606.03836v5, Section 5.1 (pp. 45–46): Definition 5.1 (open boundary condition
`H^{Λ(L)}_{OBC} = H_{Λ(L)}`), Definition 5.2 (non-degenerate uniform gap, Eq. (S148)) and
Definition 5.5 (strongly gapless, Eq. (S150)).

**Formalization Note.** The finite-volume Hamiltonian under open boundary conditions is
`D.ham (Λ(L))`. Its spectrum is the set of eigenvalues (`spectrum ℂ` of the matrix), its real
points `specR`; for a Hermitian matrix all eigenvalues are real. `λ₀` is the least eigenvalue,
non-degenerate when its eigenspace has dimension `1`.
-/

variable {V : Type} [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]

namespace Dyn

/-- The real eigenvalues of the OBC Hamiltonian `H^{Λ(L)}_{OBC} = H_{Λ(L)}`. -/
def specOBC (D : Dyn V Q) (L : ℕ) : Set ℝ :=
  {t | (t : ℂ) ∈ spectrum ℂ (D.ham (D.X.ball L))}

/-- Ground-state energy `λ₀(H^{Λ(L)}_{OBC})` (least eigenvalue). -/
def groundEnergyOBC (D : Dyn V Q) (L : ℕ) : ℝ := sInf (D.specOBC L)

/-- The ground-state energy is non-degenerate (its eigenspace is one-dimensional). -/
def NondegGroundOBC (D : Dyn V Q) (L : ℕ) : Prop :=
  Module.finrank ℂ
    (Module.End.eigenspace (Matrix.toLin' (D.ham (D.X.ball L))) (D.groundEnergyOBC L : ℂ)) = 1

/-- **Definition 5.2** with a given `γ`: for all `L > L₀` the OBC ground state is non-degenerate and
`Spec(H^{Λ(L)}) ∩ (λ₀, λ₀ + γ) = ∅` (Eq. (S148)): a non-degenerate uniform gap of at least `γ`. -/
def HasUniformGapOBC (D : Dyn V Q) (γ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L > L₀, D.NondegGroundOBC L ∧
    ∀ t ∈ D.specOBC L, ¬ (D.groundEnergyOBC L < t ∧ t < D.groundEnergyOBC L + γ)

/-- **Definition 5.2**: non-degenerate uniformly gapped under OBC. -/
def IsUniformlyGappedOBC (D : Dyn V Q) : Prop := ∃ γ : ℝ, 0 < γ ∧ D.HasUniformGapOBC γ

/-- **Definition 5.5**: strongly gapless under OBC: `∃ c > 0, ∀ ε > 0, ∃ L₀, ∀ L > L₀`, every point
of `[λ₀, λ₀ + c]` lies within `ε` of an eigenvalue (Eq. (S150)). -/
def IsStronglyGaplessOBC (D : Dyn V Q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L > L₀,
    ∀ t ∈ Set.Icc (D.groundEnergyOBC L) (D.groundEnergyOBC L + c),
      ∃ s ∈ D.specOBC L, |t - s| ≤ ε

end Dyn

end BulkSpectralGap


