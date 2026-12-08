-- Prove2me | Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas
-- name    : NotMicrocrypt_SwapMeas
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:53.3636+00:00
-- url     : https://prove2.me/theorems/21863fdd-c7fa-5ddd-a674-cc27d292ad0b
-- title:
--   The controlled-swap measurement M and its outcome laws $R_{\psi,q}$ (Section 5)
-- statement:
--   The measurement $M$ on two registers $A,B$ over $X$ (p. 16) runs as follows.
--
--   1. Prepare an ancilla $C$ in $|+\rangle$ and apply SWAP$(A,B)$ controlled on $C=1$.
--   2. Choose $\alpha\in\{0,\pi/2\}$ uniformly and measure $C$ in $\{(|0\rangle\pm e^{i\alpha}|1\rangle)/\sqrt2\}$, recording $\sigma=\pm1$.
--   3. Measure $A,B$ in the computational basis, obtaining $(x,y)$.
--
--   The outcome is $(\alpha,\sigma,x,y)$. `swapLaw ρ` is the Born-rule law of this circuit on any two-register density matrix $\rho_{AB}$. $R_{\psi,q}$ is the law on $|\psi\rangle_A\otimes|q^+\rangle_B$. $Q_\vartheta(\alpha,\sigma)=(1+\sigma\cos(\vartheta+\alpha))/4$ is the distribution (32) of p. 23.
--
--   **Formalization Note.** Outcomes are $(a,s,x,y)\in\mathrm{Bool}^2\times X^2$ with $\alpha=$ `alphaOf a` ($0$ or $\pi/2$) and $\sigma=$ `sigmaOf s` ($+1$ or $-1$). $R$ is defined from the circuit, not by formula (5), which is Lemma 5.2.
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Section 5, p. 16 (measurement M, R_{ψ,q}); (32), p. 23

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

/-!
# The controlled-swap measurement `M` and the outcome laws `R_{ψ,q}` (Section 5)

Gulati, Khurana, Tomer, *How Not to Build Microcrypt*, arXiv:2609.30253v1, §5, p. 16:

"The measurement M takes two registers A, B supported on X and performs the following steps.
1. Prepare an ancilla C in |+⟩. Apply a SWAP between A and B, controlled on C being 1.
2. Choose α ∈ {0, π/2} uniformly. Measure C in the orthonormal basis
   {(|0⟩ + e^{iα}|1⟩)/√2, (|0⟩ − e^{iα}|1⟩)/√2}, recording the outcome σ ∈ {±1}.
3. Measure A, B in the computational basis, obtaining the ordered pair (x, y). Output (α, σ, x, y)."

"For a normalized state |ψ⟩ on X and a probability distribution q on X, let R_{ψ,q} be the output
distribution of M on |ψ⟩_A ⊗ |q⁺⟩_B."

**Formalization Note.** The outcome `(α, σ, x, y) ∈ Z = {0, π/2} × {−1, 1} × X × X` is encoded as
`(a, s, x, y) : Bool × Bool × X × X` with `α = alphaOf a` (`false ↦ 0`, `true ↦ π/2`) and
`σ = sigmaOf s` (`false ↦ +1`, `true ↦ −1`). The law is the Born rule of the circuit above, applied
to an arbitrary two-register density matrix `ρ_{AB}` (the uniform choice of `α` contributes the
factor `1/2`); `R_{ψ,q}` is its value on `|ψ⟩⟨ψ| ⊗ |q⁺⟩⟨q⁺|`. It is not defined by formula (5)
(that formula is Lemma 5.2).
-/

noncomputable section

open scoped BigOperators Matrix

namespace NotMicrocrypt

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The measurement basis angle: `alphaOf false = 0`, `alphaOf true = π/2`. -/
def alphaOf (a : Bool) : ℝ := if a then Real.pi / 2 else 0

/-- The recorded sign: `sigmaOf false = +1`, `sigmaOf true = −1`. -/
def sigmaOf (s : Bool) : ℝ := if s then -1 else 1

/-- The input of step 1: `|+⟩⟨+|_C ⊗ ρ_{AB}` on the registers `(C, A, B)`. -/
def swapInput (ρ : Matrix (X × X) (X × X) ℂ) : Matrix (Bool × X × X) (Bool × X × X) ℂ :=
  Matrix.of fun i j => (1 / 2 : ℂ) * ρ (i.2.1, i.2.2) (j.2.1, j.2.2)

/-- The controlled SWAP of `A` and `B`, controlled on `C = 1`:
`|0, x, y⟩ ↦ |0, x, y⟩`, `|1, x, y⟩ ↦ |1, y, x⟩`. -/
def cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then
      (if i.1 then (if i.2.1 = j.2.2 ∧ i.2.2 = j.2.1 then 1 else 0)
       else (if i.2.1 = j.2.1 ∧ i.2.2 = j.2.2 then 1 else 0))
    else 0

/-- The measurement vector of outcome `(σ, x, y)` for the basis angle `α`:
`((|0⟩ + σ e^{iα}|1⟩)/√2)_C ⊗ |x⟩_A ⊗ |y⟩_B`. -/
def swapMeasVec (a s : Bool) (x y : X) : Bool × X × X → ℂ := fun i =>
  if i.2.1 = x ∧ i.2.2 = y then
    (if i.1 then (sigmaOf s : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)
     else 1 / (Real.sqrt 2 : ℂ))
  else 0

/-- **The outcome law of the controlled-swap measurement `M`** on a two-register state `ρ_{AB}`:
`Pr[(α, σ, x, y)] = ½ · ⟨w_{α,σ,x,y}| CSWAP (|+⟩⟨+| ⊗ ρ) CSWAP† |w_{α,σ,x,y}⟩`, the factor `½`
being the uniform choice of `α`. -/
def swapLaw (ρ : Matrix (X × X) (X × X) ℂ) : Bool × Bool × X × X → ℝ := fun o =>
  (1 / 2) * (star (swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2) ⬝ᵥ
    ((cswap * swapInput ρ * (cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ).conjTranspose) *ᵥ
      swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2)).re

/-- The product vector `|u⟩_A ⊗ |v⟩_B`. -/
def tensorVec (u v : X → ℂ) : X × X → ℂ := fun i => u i.1 * v i.2

/-- **`R_{ψ,q}`** (p. 16): the outcome distribution of `M` on `|ψ⟩_A ⊗ |q⁺⟩_B`. -/
def R (ψ : X → ℂ) (q : X → ℝ) : Bool × Bool × X × X → ℝ :=
  swapLaw (proj (tensorVec ψ (qsample q)))

/-- The distribution `Q_ϑ(α, σ) = (1 + σ cos(ϑ + α))/4` on `{0, π/2} × {−1, 1}` (32), p. 23. -/
def Qang (ϑ : ℝ) : Bool × Bool → ℝ := fun o => (1 + sigmaOf o.2 * Real.cos (ϑ + alphaOf o.1)) / 4

end NotMicrocrypt


