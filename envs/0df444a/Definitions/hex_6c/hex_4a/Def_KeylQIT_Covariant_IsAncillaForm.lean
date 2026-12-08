-- Prove2me | Definitions.hex_6c.hex_4a.Def_KeylQIT_Covariant_IsAncillaForm
-- name    : KeylQIT_Covariant_IsAncillaForm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:28:40.47495+00:00
-- url     : https://prove2.me/theorems/6c4afa68-2b58-5a5f-b4b9-6af06d608dc8
-- title:
--   Partial trace, Schrödinger dual $T^*$ and the ancilla form $T^*(\rho)=\operatorname{tr}_K(U(\rho\otimes\rho_0)U^*)$ (3.33)
-- statement:
--   Let $H=\mathbb C^n$, $K=\mathbb C^k$, $H\otimes K=\mathbb C^{n\times k}$.
--
--   - The **partial trace** of $\rho\in B(H\otimes K)$ over $K$ is $\operatorname{tr}_K\rho\in B(H)$, $(\operatorname{tr}_K\rho)_{ij}=\sum_a\rho_{(i,a),(j,a)}$, the unique operator with $\operatorname{tr}[\operatorname{tr}_K(\rho)A]=\operatorname{tr}(\rho\,A\otimes\mathbb 1)$ (2.7).
--   - For $\psi\in K$, $|\psi\rangle\langle\psi|$ is the matrix $\psi_a\overline{\psi_b}$; for a unit vector it is the pure state given by $\psi$.
--   - The **Schrödinger dual** of a linear map $T:B(H)\to B(H)$ is the map $T^*$ with $\operatorname{tr}(T^*(\rho)A)=\operatorname{tr}(\rho\,T(A))$ for all $A$ (the book's $T^*\rho(A)=\rho(TA)$, p. 20, with states written as density matrices); $(T^*\rho)_{ij}=\operatorname{tr}(\rho\,T(E_{ji}))$. It is the published definition `QCMILowerBound.hsDual`.
--   - A linear map $T:B(H)\to B(H)$ has the **ancilla form** given by a unitary $U$ on $H\otimes K$ and a unit vector $\psi\in K$ (environment state $\rho_0=|\psi\rangle\langle\psi|$) when
--   $$T^*(\rho)=\operatorname{tr}_K\big(U(\rho\otimes\rho_0)U^*\big)\qquad\text{for every }\rho\quad(3.33).$$
--
--   **Formalization Note** (3.33) is required for every operator $\rho$, not only for density operators; the two are equivalent because both sides are linear in $\rho$ and density operators span $B(H)$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (3.33), p. 31, with Equation (2.7), p. 15, and the dual map of p. 20

import Mathlib
import Definitions.hex_f8.hex_d5.Def_QCMILowerBound_hsDual
import Definitions.hex_b5.hex_78.Def_KeylQIT_Channels_IsDensityOperator
import Definitions.hex_0e.hex_f1.Def_KeylQIT_Channels_partialTrace

open scoped Matrix Kronecker

namespace KeylQIT.Covariant

/-- **Ancilla form** (3.33), Keyl, arXiv:quant-ph/0202122v1, Subsection 3.2.1, p. 31, of a linear
map `T : B(H) → B(H)`: the environment `K = ℂ^k` is prepared in the pure state `ρ₀ = |ψ⟩⟨ψ|` of a
unit vector `ψ ∈ K`, `U` is a unitary operator on `H ⊗ K`, and
`T*(ρ) = tr_K(U (ρ ⊗ ρ₀) U*)` for every `ρ`. The Schrödinger dual `T*` (`T*ρ(A) = ρ(TA)`, p. 20,
states written as density matrices) is the published `QCMILowerBound.hsDual`: the unique map with
`tr(T*(ρ) A) = tr(ρ T(A))` for all `A`, entries `(T*ρ)_{ij} = tr(ρ T(E_{ji}))`. -/
def IsAncillaForm {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (U : Matrix (n × k) (n × k) ℂ) (ψ : k → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1 ∧ U ∈ Matrix.unitaryGroup (n × k) ℂ ∧
    ∀ ρ : Matrix n n ℂ, QCMILowerBound.hsDual T ρ = KeylQIT.Channels.partialTrace (U * (ρ ⊗ₖ KeylQIT.Channels.ketbra ψ) * Uᴴ)

end KeylQIT.Covariant


