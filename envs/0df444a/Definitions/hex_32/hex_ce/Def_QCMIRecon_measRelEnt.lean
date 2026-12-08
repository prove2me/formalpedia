-- Prove2me | Definitions.hex_32.hex_ce.Def_QCMIRecon_measRelEnt
-- name    : QCMIRecon_measRelEnt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:23.557903+00:00
-- url     : https://prove2.me/theorems/32ce8a26-9226-551e-b72a-6a5c859acd42
-- title:
--   Measured relative entropy $\mathbb{M}S(\rho\|\sigma)$ (Eq. (5))
-- statement:
--   Let $S(\rho\|\sigma)=\operatorname{tr}[\rho(\log\rho-\log\sigma)]$ be the quantum relative entropy ($+\infty$ unless $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, base 2). The **measured relative entropy** is
--
--   $$
--   \mathbb{M}S(\rho\|\sigma)=\max_{M\in\mathcal M}S(M(\rho)\|M(\sigma)),
--   $$
--
--   where $\mathcal M$ is the set of quantum-classical channels $M(\rho)=\sum_k\operatorname{tr}(M_k\rho)|k\rangle\langle k|$, $\{M_k\}$ a POVM with finitely many outcomes and $\{|k\rangle\}$ an orthonormal basis.
--
--   **Formalization Note** $S$ is the published `WildeQIT.QMemory.qRelEntropy` and POVMs are the published `QAlgorithms.IsPOVM`. The maximum is a supremum in `EReal` over every outcome set `Fin m`, $m\in\mathbb N$, so no number of outcomes is fixed and non-projective POVMs are included. $\{|k\rangle\}$ is the standard basis; the relative entropy is unitarily invariant, so any orthonormal basis gives the same value.
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Eq. (5), p. 2

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy

open Matrix

namespace QCMIRecon

/-!
# Measured relative entropy

arXiv:1411.4921v4, p. 2, Eq. (5): `S(ρ‖σ) := tr[ρ(log ρ − log σ)]` is the quantum relative entropy and

  `MS(ρ‖σ) = max_{M ∈ 𝓜} S(M(ρ)‖M(σ))`,

where `𝓜` is the set of all quantum-classical channels `M(ρ) = Σ_k tr(M_k ρ)|k⟩⟨k|`, `{M_k}` a POVM
and `{|k⟩}` an orthonormal basis.

* `S` is the published `WildeQIT.QMemory.qRelEntropy`: base 2, valued in `EReal`, `+∞` unless
  `supp ρ ⊆ supp σ`.
* A POVM is the published `QAlgorithms.IsPOVM` (positive semidefinite effects summing to `I`). The
  outcome set is `Fin m` for an arbitrary `m : ℕ`, so every finite outcome set occurs (up to
  relabelling); `{|k⟩}` is the standard basis of `ℂ^m` (the relative entropy is unitarily
  invariant, so the choice of orthonormal basis does not matter).
* `qcOutput M ρ = Σ_k tr(M_k ρ)|k⟩⟨k|` is the diagonal matrix of outcome probabilities.
* The `max` is written as a supremum in `EReal` over all `m` and all POVMs with `m` outcomes.
-/

/-- The quantum-classical channel `M(ρ) = Σ_k tr(M_k ρ) |k⟩⟨k|` of a POVM `{M_k}_{k ∈ Fin m}`. -/
def qcOutput {ι : Type} [Fintype ι] {m : ℕ} (M : Fin m → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun k => (M k * ρ).trace

/-- Measured relative entropy `MS(ρ‖σ) = sup_M S(M(ρ)‖M(σ))` over all POVMs with finitely many
outcomes (Eq. (5)), base 2, in `EReal`. -/
noncomputable def measRelEnt {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : EReal :=
  ⨆ (m : ℕ) (M : {M : Fin m → Matrix ι ι ℂ // QAlgorithms.IsPOVM M}),
    WildeQIT.QMemory.qRelEntropy (qcOutput M.1 ρ) (qcOutput M.1 σ)

end QCMIRecon


