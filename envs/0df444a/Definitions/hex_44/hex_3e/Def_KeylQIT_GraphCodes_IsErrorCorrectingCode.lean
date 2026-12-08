-- Prove2me | Definitions.hex_44.hex_3e.Def_KeylQIT_GraphCodes_IsErrorCorrectingCode
-- name    : KeylQIT_GraphCodes_IsErrorCorrectingCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:58.897297+00:00
-- url     : https://prove2.me/theorems/443e7df4-3f38-5f69-913f-e0e568d557e2
-- title:
--   Error correcting code for an error space 𝔈 (an isometry V with a decoding channel for every channel (4.26)), p. 52
-- statement:
--   Let $\mathcal H,\mathcal K$ be finite-dimensional Hilbert spaces and $\mathfrak E\subset\mathcal B(\mathcal K)$ a linear subspace of error operators. An isometry $V:\mathcal H\to\mathcal K$ is an **error correcting code** for $\mathfrak E$ if for every channel $T$ of the form
--   $$T_*(\rho)=\sum_j F_j\rho F_j^*,\qquad F_j\in\mathfrak E\qquad(4.26)$$
--   there is a decoding channel $D:\mathcal B(\mathcal H)\to\mathcal B(\mathcal K)$ with $D_*\big(T_*(V\rho V^*)\big)=\rho$ for all states $\rho\in\mathcal S(\mathcal H)$.
--
--   **Formalization Note.** $\mathcal H=\mathbb C^\iota$, $\mathcal K=\mathbb C^\kappa$ for finite index types; operators are matrices; states are density matrices (positive semidefinite, trace one, `IsDensityMatrix`). Channels are unital completely positive maps in the Heisenberg picture (standing assumption, Subsection 2.3.1); by the Kraus form (Corollary 2.3.3) a channel $T$ with $T_*(\rho)=\sum_jF_j\rho F_j^*$ is a finite family with $\sum_jF_j^*F_j=\mathbb 1$, and a decoding channel $D$ is a finite family $R_i:\mathcal K\to\mathcal H$ with $\sum_iR_i^*R_i=\mathbb 1_{\mathcal K}$, acting in the Schrödinger picture as $D_*(\sigma)=\sum_iR_i\sigma R_i^*$. The isometry requirement $V^*V=\mathbb 1$ is part of the definition.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, definition of an error correcting code (with (4.26)), p. 52

import Mathlib

/-!
# Error correcting codes for an error space — Keyl, arXiv:quant-ph/0202122v1, Section 4.4, p. 52

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, p. 52 (PDF 53):
"Assume instead that `𝔈 ⊂ 𝓑(𝒦)` is a linear subspace of 'error operators' and `T` is any channel
given by `T_*(ρ) = Σ_j F_j ρ F_j^*`, `F_j ∈ 𝔈` (4.26). An isometry `V : 𝓗 → 𝒦` is called an
*error correcting code* for `𝔈` if for each `T` of the form (4.26) there is a decoding channel
`D : 𝓑(𝓗) → 𝓑(𝒦)` with `D_*(T(VρV^*)) = ρ` for all `ρ ∈ 𝓢(𝓗)`."

Encoding. Finite-dimensional Hilbert spaces `𝓗 = ℂ^ι`, `𝒦 = ℂ^κ` (finite index types), operators are
matrices. Channels are unital completely positive maps in the Heisenberg picture (Section 2.3); in
finite dimension (Corollary 2.3.3, Kraus form) a channel `T : 𝓑(𝒦) → 𝓑(𝒦)` with
`T_*(ρ) = Σ_j F_j ρ F_j^*` is exactly a finite family `F_j` with `Σ_j F_j^* F_j = 𝟙` (unitality of
`T`), and a decoding channel `D : 𝓑(𝓗) → 𝓑(𝒦)` is a finite family `R_i : 𝒦 → 𝓗`
(`Matrix ι κ ℂ`) with `Σ_i R_i^* R_i = 𝟙_𝒦`, acting in the Schrödinger picture as
`D_*(σ) = Σ_i R_i σ R_i^*`. States `𝓢(𝓗)` are density matrices (positive, trace one).
-/

namespace KeylQIT.GraphCodes

open Matrix ComplexOrder

/-- `ρ ∈ 𝓢(𝓗)`: a density matrix, i.e. positive semidefinite with trace one. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `V : 𝓗 → 𝒦` is an *error correcting code* for the error space `𝔈 ⊂ 𝓑(𝒦)` (p. 52): `V` is an
isometry, and for every channel `T` with Kraus operators `F_j ∈ 𝔈` (`Σ_j F_j^* F_j = 𝟙`, (4.26)) there
is a decoding channel `D` (Kraus operators `R_i : 𝒦 → 𝓗`, `Σ_i R_i^* R_i = 𝟙`) with
`D_*(T_*(VρV^*)) = ρ` for every density matrix `ρ` on `𝓗`. -/
def IsErrorCorrectingCode {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (E : Submodule ℂ (Matrix κ κ ℂ)) : Prop :=
  Vᴴ * V = 1 ∧
    ∀ (r : ℕ) (F : Fin r → Matrix κ κ ℂ), (∀ j, F j ∈ E) → ∑ j, (F j)ᴴ * F j = 1 →
      ∃ (s : ℕ) (R : Fin s → Matrix ι κ ℂ), ∑ i, (R i)ᴴ * R i = 1 ∧
        ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ →
          ∑ i, R i * (∑ j, F j * (V * ρ * Vᴴ) * (F j)ᴴ) * (R i)ᴴ = ρ

end KeylQIT.GraphCodes


