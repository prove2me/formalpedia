-- Prove2me | Definitions.hex_7e.hex_2d.Def_DiasRalphCVRepeater_Teleport
-- name    : DiasRalphCVRepeater_Teleport
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:20.225355+00:00
-- url     : https://prove2.me/theorems/7e2dd73f-ef5e-5528-a028-b966234b0b3a
-- title:
--   CV teleportation: EPR resource (9), dual-homodyne eigenvector (13) and conditional state (14)
-- statement:
--   - **EPR resource (9).** $|\chi\rangle_{RB}=\sqrt{1-\chi^2}\sum_{n\ge0}\chi^n|n\rangle_R|n\rangle_B$, given by its coefficients $\langle r,b|\chi\rangle=\sqrt{1-\chi^2}\,\chi^r$ if $r=b$ and $0$ otherwise.
--   - **Dual-homodyne eigenvector (13).** For the outcome $\beta\in\mathbb C$, $|\beta\rangle_{AR}=\frac1{\sqrt\pi}\sum_n D_A(\beta)|n\rangle_A|n\rangle_R$, with coefficients $\langle a,r|\beta\rangle=\frac1{\sqrt\pi}\langle a|D(\beta)|r\rangle$. It is not normalisable and is used only through the partial inner product below.
--   - **Conditional state (14).** For an input $|\psi\rangle_A$, the unnormalised state of mode $B$ after outcome $\beta$ is $|\psi(\beta)\rangle={}_{AR}\langle\beta|\big(|\psi\rangle_A|\chi\rangle_{RB}\big)$, i.e.
--   $$\langle b|\psi(\beta)\rangle=\sum_a\sum_r\overline{\langle a,r|\beta\rangle}\,\psi_a\,\langle r,b|\chi\rangle .$$
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Appendix A, p. 6, eqs. (9), (13), (14)

import Mathlib
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock

/-!
# CV teleportation: EPR resource, dual-homodyne projection, conditional state

Dias, Ralph, arXiv:1611.02794v1, Appendix A, p. 6, eqs. (9), (13), (14).

* `epr χ r b = ⟨r|_R⟨b|_B |χ⟩_RB`: the two-mode squeezed state
  `|χ⟩_RB = √(1−χ²) ∑ₙ χⁿ |n⟩_R|n⟩_B` (9).
* `homodyneKet β a r = ⟨a|_A⟨r|_R |β⟩_AR`: the dual-homodyne eigenvector
  `|β⟩_AR = (1/√π) ∑ₙ D_A(β)|n⟩_A|n⟩_R` (13), coefficient `(1/√π) ⟨a|D(β)|r⟩`
  (not normalisable; used only through the partial inner product below).
* `condState χ β ψ = ⟨β|_AR (|ψ⟩_A ⊗ |χ⟩_RB)` (14), the unnormalised state of mode `B`
  conditioned on the outcome `β ∈ ℂ`:
  `⟨b|ψ(β)⟩ = ∑_a ∑_r conj(⟨a,r|β⟩) ψ_a ⟨r,b|χ⟩`.
-/

noncomputable section

open scoped ComplexConjugate

namespace DiasRalphCVRepeater

/-- Coefficients of the two-mode squeezed (EPR) state (9):
`⟨r|_R⟨b|_B|χ⟩_RB = √(1−χ²) χʳ` if `r = b`, else `0`. -/
def epr (χ : ℝ) (r b : ℕ) : ℂ :=
  if r = b then ((Real.sqrt (1 - χ ^ 2) * χ ^ r : ℝ) : ℂ) else 0

/-- Coefficients of the dual-homodyne eigenvector (13):
`⟨a|_A⟨r|_R|β⟩_AR = (1/√π) ⟨a|D(β)|r⟩`. -/
def homodyneKet (β : ℂ) (a r : ℕ) : ℂ :=
  ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
    QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix β a r

/-- The conditional (unnormalised) state of mode `B` after the dual-homodyne outcome `β` (14):
`⟨b|ψ(β)⟩ = ∑_a ∑_r conj(⟨a|_A⟨r|_R|β⟩_AR) ⟨a|ψ⟩ ⟨r|_R⟨b|_B|χ⟩_RB`. -/
def condState (χ : ℝ) (β : ℂ) (ψ : ℕ → ℂ) : ℕ → ℂ :=
  fun b => ∑' a, ∑' r, conj (homodyneKet β a r) * ψ a * epr χ r b

end DiasRalphCVRepeater


