-- Prove2me | Definitions.hex_27.hex_82.Def_StandardModelLagrangian_Dirac
-- name    : StandardModelLagrangian_Dirac
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:37:46.794539+00:00
-- url     : https://prove2.me/theorems/27820f66-857e-537f-984e-57025f1b2e3b
-- title:
--   Dirac spinors, chiral gamma matrices and charge conjugation
-- statement:
--   The Dirac structure of eqs. (15)–(18). `diracSpinor` builds the four-component Dirac spinor $\psi = (\psi_L, \psi_R)$ from a left- and a right-handed two-component Weyl spinor. `gammaMu μ` is the Dirac gamma matrix $\gamma^\mu = \begin{pmatrix} 0 & \sigma^\mu \\ \tilde\sigma^\mu & 0\end{pmatrix}$ in the chiral representation, a $4\times 4$ complex matrix indexed by `Fin 2 ⊕ Fin 2`. The charge conjugates close the set: $\psi^c = -i\gamma^2\psi^*$ for a Dirac spinor, and for Weyl spinors $\psi_L^c = -i\sigma^2\psi_R^*$ and $\psi_R^c = i\sigma^2\psi_L^*$, where $\sigma^2$ is the second Pauli matrix of eq. (9).
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (15), (16), (17) and (18);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl

/-!
# Standard Model Lagrangian — Dirac spinors and gamma matrices

The four-component Dirac fermions built from the left- and right-handed
two-component fields, eqs. (15)–(17); the Dirac gamma matrices in the chiral
representation, eq. (18); and the charge-conjugation relations
`ψ^c = -iγ²ψ*`, `ψ_L^c = -iσ²ψ_R*`, `ψ_R^c = iσ²ψ_L*`.
-/

noncomputable section
namespace StandardModelLagrangian

open scoped Matrix

/-- A four-component Dirac spinor from a left- and a right-handed Weyl
spinor: `ψ = (ψ_L, ψ_R)` (eqs. (15)–(17)). -/
def diracSpinor (L R : Fin 2 → ℂ) : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim L R

/-- The Dirac gamma matrices in the chiral representation,
`γ^μ = [[0, σ^μ], [σ̃^μ, 0]]` (eq. (18)). -/
def gammaMu (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (sigmaMu μ) (sigmaTildeMu μ)
    (0 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The charge conjugate of a four-component Dirac spinor:
`ψ^c = -iγ²ψ*`. -/
def chargeConjugate (ψ : Fin 2 ⊕ Fin 2 → ℂ) : Fin 2 ⊕ Fin 2 → ℂ := fun i =>
  -Complex.I * ∑ j, (gammaMu 2 i j) * star (ψ j)

/-- The charge conjugate of a left-handed Weyl spinor:
`ψ_L^c = -iσ²ψ_R*`, where `σ²` here is the second Pauli matrix
`(σ^2)_{ab}` of eq. (9). -/
def chargeConjugateL (ψR : Fin 2 → ℂ) : Fin 2 → ℂ := fun a =>
  -Complex.I * ∑ b, (sigmaMu 2 a b) * star (ψR b)

/-- The charge conjugate of a right-handed Weyl spinor:
`ψ_R^c = iσ²ψ_L*`. -/
def chargeConjugateR (ψL : Fin 2 → ℂ) : Fin 2 → ℂ := fun a =>
  Complex.I * ∑ b, (sigmaMu 2 a b) * star (ψL b)

end StandardModelLagrangian
end


