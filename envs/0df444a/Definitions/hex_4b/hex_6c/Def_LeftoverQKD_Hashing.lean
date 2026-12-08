-- Prove2me | Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
-- name    : LeftoverQKD_Hashing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:22.454376+00:00
-- url     : https://prove2.me/theorems/4b6cfb92-4ee4-5954-b4cd-13615f64a37e
-- title:
--   Hash families, 2*-universality (A5), (A35) and the secrecy quantity $\Delta(\rho,\mathcal H)$ (1)
-- statement:
--   Let $\mathcal H=\{h_s:\mathcal X\to\mathcal Z\}_{s\in\mathcal S}$ be a finite indexed hash family; the seed $S$ is uniform on $\mathcal S$ and independent of $XE$. The collision probability of $x,x'$ is $\Pr_S[h_S(x)=h_S(x')]=|\{s: h_s(x)=h_s(x')\}|/|\mathcal S|$. The family is **2\*-universal** if $\Pr_S[h_S(x)=h_S(x')]=1/|\mathcal Z|$ for all $x\ne x'$ (A5), and satisfies **(A35)** with parameter $\mu\ge0$ if $\Pr_S[h_S(x)=h_S(x')]\le(1+\mu)/|\mathcal Z|$ for all $x\ne x'$ ($\mu=0$ is ordinary 2-universality).
--
--   For $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\rho^x_E$, the output with seed $s$ is $\omega^s_{ZE}=\sum_x|h_s(x)\rangle\langle h_s(x)|\otimes\rho^x_E$, $\rho_E=\sum_x\rho^x_E$ and $\pi_Z=I_Z/|\mathcal Z|$. The **secrecy quantity** is (1)
--   $$\Delta(\rho,\mathcal H)=\mathbb E_S\Big[\tfrac12\big\|\omega^S_{ZE}-\pi_Z\otimes\rho_E\big\|_1\Big].$$
--
--   **Formalization Note.** $\omega^s_{ZE}$ is the CQ operator on $\mathcal Z\times E$ with blocks $\sum_{x:h_s(x)=z}\rho^x_E$ and $\pi_Z\otimes\rho_E$ the CQ operator with blocks $\rho_E/|\mathcal Z|$; the expectation over the uniform seed is the average over the finite type $\mathcal S$.
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Eq. (1), p. 3; Appendix A.1, Eq. (A5), p. 15; Eq. (A35), p. 20

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-!
# Hash families, collision probabilities and the secrecy quantity `Δ(ρ, H)`

Tan, Regula, Tomamichel, arXiv:2609.38306v1, Eq. (1), p. 3; Appendix A.1, Eq. (A5), p. 15;
Eq. (A35), p. 20.

* A finite indexed hash family `H = {h_s : X → Z}_{s ∈ S}`; the seed `S` is uniform on the finite
  set `S` and independent of `XE`. The collision probability of `x, x'` is
  `Pr_S[h_S(x) = h_S(x')] = |{s : h_s(x) = h_s(x')}| / |S|`.
* **2\*-universal** (A5): `Pr_S[h_S(x) = h_S(x')] = 1/|Z|` for all `x ≠ x'`.
* **(ordinary) 2-universal**: `Pr_S[h_S(x) = h_S(x')] ≤ 1/|Z|` for all `x ≠ x'`.
* **(A35)** for `μ ≥ 0`: `Pr_S[h_S(x) = h_S(x')] ≤ (1 + μ)/|Z|` for all `x ≠ x'`.
* For `ρ_XE = Σ_x |x⟩⟨x| ⊗ ρ^x_E`, the output with seed `s` is `ω^s_ZE = Σ_x |h_s(x)⟩⟨h_s(x)| ⊗ ρ^x_E`,
  `ρ_E = Σ_x ρ^x_E`, `π_Z = I_Z/|Z|`, and (1)
  `Δ(ρ, H) = E_S[½ ‖ω^S_ZE − π_Z ⊗ ρ_E‖₁]`.

**Formalization Note.** `ω^s_ZE` is the CQ operator on `Z × E` with blocks
`Σ_{x : h_s(x) = z} ρ^x_E`, and `π_Z ⊗ ρ_E` the CQ operator with blocks `ρ_E / |Z|`. The expectation
over the uniform seed is the average over the finite type `S`.
-/

variable {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype S]
  [Fintype E] [DecidableEq E]

/-- Collision probability `Pr_S[h_S(x) = h_S(x')]` for the uniform seed `S` on `S`. -/
noncomputable def collProb (h : S → X → Z) (x x' : X) : ℝ :=
  ((Finset.univ.filter fun s => h s x = h s x').card : ℝ) / (Fintype.card S : ℝ)

/-- **2\*-universal** family (A5): every two distinct inputs collide with probability exactly
`1/|Z|`. -/
def IsTwoStarUniversal (h : S → X → Z) : Prop :=
  ∀ x x', x ≠ x' → collProb h x x' = 1 / (Fintype.card Z : ℝ)

/-- **(A35)**: every two distinct inputs collide with probability at most `(1 + μ)/|Z|`
(`μ = 0`: ordinary 2-universality). -/
def IsAlmostTwoUniversal (μ : ℝ) (h : S → X → Z) : Prop :=
  ∀ x x', x ≠ x' → collProb h x x' ≤ (1 + μ) / (Fintype.card Z : ℝ)

/-- Blocks of the hashed output `ω^s_ZE = Σ_x |h_s(x)⟩⟨h_s(x)| ⊗ ρ^x_E`. -/
noncomputable def hashBlocks (ρ : X → Matrix E E ℂ) (h : S → X → Z) (s : S) (z : Z) :
    Matrix E E ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => h s x = z), ρ x

/-- The marginal `ρ_E = Tr_X ρ_XE = Σ_x ρ^x_E`. -/
noncomputable def margE (ρ : X → Matrix E E ℂ) : Matrix E E ℂ :=
  ∑ x, ρ x

/-- **Secrecy quantity** (1): `Δ(ρ, H) = E_S[½ ‖ω^S_ZE − π_Z ⊗ ρ_E‖₁]`, the seed uniform on `S`. -/
noncomputable def secrecy (ρ : X → Matrix E E ℂ) (h : S → X → Z) : ℝ :=
  (1 / (Fintype.card S : ℝ)) * ∑ s, (1 / 2 : ℝ) *
    WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
      cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ))

end LeftoverQKD


