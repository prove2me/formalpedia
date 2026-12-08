-- Prove2me | Definitions.hex_59.hex_7f.Def_SharpQCap_CoherentInfo
-- name    : SharpQCap_CoherentInfo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:56.534667+00:00
-- url     : https://prove2.me/theorems/597fe743-d4d3-588a-9fd8-2e4973b9a9d0
-- title:
--   Coherent information $I_c(\rho,\mathcal N)$ and $Q^{(1)}(\mathcal N)$
-- statement:
--   For a channel $\mathcal N:A'\to B$ and a state $\rho$ on $A'$, the **coherent information** is $I_c(\rho,\mathcal N)=H(B)_\omega-H(E)_\omega=H(\mathcal N(\rho))-H(\mathcal N^c(\rho))$, with $H$ the von Neumann entropy in bits (Eq. (15)), and $Q^{(1)}(\mathcal N)=\max_\rho I_c(\rho,\mathcal N)$ (Eq. (16)).
--
--   **Formalization Note.** The reduced states of $\omega_{RBE}=(\mathrm{id}_R\otimes V)\psi_{RA'}(\mathrm{id}_R\otimes V^\dagger)$ on $B$ and $E$ are $\mathcal N(\rho)$ and $\mathcal N^c(\rho)$, so the purification is not needed; the entropy of $\mathcal N^c(\rho)$ does not depend on the Stinespring isometry. $Q^{(1)}$ is the supremum in `EReal` over density operators (the maximum exists by compactness).
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Sec. II.D, Eqs. (15)–(16), p. 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels

/-!
# Coherent information and `Q^(1)`

Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Sec. II.D, p. 4:
"Let `V : H_{A′} → H_B ⊗ H_E` be a Stinespring isometry of `N`, let `ψ_{RA′}` purify an input state
`ρ_{A′}`, and let `ω_{RBE} := (id_R ⊗ V)ψ_{RA′}(id_R ⊗ V†)`. With `H(X)_ω` the von Neumann entropy of
the reduced state on `X`, the coherent information is `I_c(ρ_{A′}, N) := H(B)_ω − H(E)_ω` (15) …
and `Q^(1)(N) := max_{ρ_{A′}} I_c(ρ_{A′}, N)` (16)."

The reduced states of `ω_{RBE}` on `B` and on `E` are `N(ρ)` and `N^c(ρ)`, so
`I_c(ρ, N) = H(N(ρ)) − H(N^c(ρ))` (independent of the purification; the entropy of `N^c(ρ)` does
not depend on the Stinespring isometry chosen). Entropies are the published von Neumann entropy
in bits. `Q^(1)` is the supremum in `EReal` over density operators (the maximum is attained by
compactness; the `EReal` supremum is the true one).
-/

open Matrix

namespace SharpQCap

open WildeQIT

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- `I_c(ρ, N) = H(N(ρ)) − H(N^c(ρ))` in bits (Eq. (15)). -/
noncomputable def coherentInfo (N : QChannel A' B) (ρ : Matrix A' A' ℂ) : ℝ :=
  letI : DecidableEq N.ι := Classical.decEq _
  ShadowTomography.QuantumLB.vnEntropy (N.apply ρ) -
    ShadowTomography.QuantumLB.vnEntropy (compl N ρ)

/-- `Q^(1)(N) = max_ρ I_c(ρ, N)` over density operators `ρ` on `A′` (Eq. (16)), in `EReal`. -/
noncomputable def Q1 (N : QChannel A' B) : EReal :=
  sSup {x : EReal | ∃ ρ : Matrix A' A' ℂ, IsDensityOperator ρ ∧ x = (coherentInfo N ρ : EReal)}

end SharpQCap


