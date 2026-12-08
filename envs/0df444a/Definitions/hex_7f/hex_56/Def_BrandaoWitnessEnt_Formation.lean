-- Prove2me | Definitions.hex_7f.hex_56.Def_BrandaoWitnessEnt_Formation
-- name    : BrandaoWitnessEnt_Formation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:24.932325+00:00
-- url     : https://prove2.me/theorems/7f5652f4-1694-509b-8d43-cfa04a2dc4e9
-- title:
--   The entropy of entanglement $E_E$ and the entanglement of formation $E_F$ (Eq. (74))
-- statement:
--   For a vector $\psi$ on $\mathbb C^a\otimes\mathbb C^b$ with coefficient matrix $M_\psi$, the reduced state is $\operatorname{Tr}_B|\psi\rangle\langle\psi|=M_\psi M_\psi^\dagger$. The **entropy of entanglement** $E_E(\psi)=-\sum_i\lambda_i\log\lambda_i$ is the von Neumann entropy of the reduced state; for a unit vector with Schmidt coefficients $c_j$ it is $-\sum_jc_j^2\log c_j^2$. The **entanglement of formation** (Eq. (74)) is
--   $$E_F(\rho)=\inf\Big\{\sum_ip_iE_E(\psi_i):\ \sum_ip_i|\psi_i\rangle\langle\psi_i|=\rho\Big\}$$
--   over finite ensembles of probabilities $p_i$ and unit vectors $\psi_i$.
--
--   **Formalization Note** The logarithm is natural (`Real.negMulLog`). Sec. XII does not fix the base, and Eq. (78) does not depend on it. For a density operator the set is nonempty (spectral decomposition) and bounded below by $0$, so `sInf` is the paper's minimum.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, pp. 12-13, Eqs. (74), (75)

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# The entropy of entanglement and the entanglement of formation

Brandão, arXiv:quant-ph/0503152v10, pp. 12-13, Eqs. (74), (75) and the text before (78).

* For a vector `ψ` on `ℂ^a ⊗ ℂ^b` let `M_ψ` be its coefficient matrix, `(M_ψ)_{ij} = ψ(i,j)`;
  the reduced state is `Tr_B |ψ⟩⟨ψ| = M_ψ M_ψ†`. The **entropy of entanglement** `E_E(ψ)` is
  its von Neumann entropy `−Σ_i λ_i log λ_i` (natural logarithm, `Real.negMulLog`); for a unit
  vector with Schmidt coefficients `c_j` this is `−Σ_j c_j² log c_j²`.
* The **entanglement of formation** (Eq. (74)) is
  `E_F(ρ) = inf Σ_i p_i E_E(ψ_i)` over finite ensembles of unit vectors with
  `Σ_i p_i |ψ_i⟩⟨ψ_i| = ρ`. For a density operator the set is nonempty (spectral
  decomposition) and bounded below by `0`.
-/

/-- The coefficient matrix `(M_ψ)_{ij} = ψ(i, j)` of a vector on `ℂ^a ⊗ ℂ^b`. -/
def coeffMat {a b : Type*} (ψ : a × b → ℂ) : Matrix a b ℂ := fun i j => ψ (i, j)

/-- The entropy of entanglement: the von Neumann entropy (natural logarithm) of the reduced
state `Tr_B |ψ⟩⟨ψ| = M_ψ M_ψ†`. -/
noncomputable def entropyEnt {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : ℝ :=
  ∑ i, Real.negMulLog ((isHermitian_mul_conjTranspose_self (coeffMat ψ)).eigenvalues i)

/-- Eq. (74): the entanglement of formation. -/
noncomputable def EF {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (N : ℕ) (p : Fin N → ℝ) (ψ : Fin N → a × b → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
      ρ = ∑ i, p i • vecMulVec (ψ i) (star (ψ i)) ∧ x = ∑ i, p i * entropyEnt (ψ i)}

end BrandaoWitnessEnt


