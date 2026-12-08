-- Prove2me | Definitions.hex_b1.hex_50.Def_DiasRalphCVRepeater_Output
-- name    : DiasRalphCVRepeater_Output
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:23.248559+00:00
-- url     : https://prove2.me/theorems/b150c953-c9fc-5095-9aab-18616a8e1cdd
-- title:
--   Output (25) of the single-scissor protocol, success probability (26) and variance (28)
-- statement:
--   For a coherent input $|\alpha\rangle$, entanglement strength $\chi$, transmission $\eta$, NLA gain $g$ ($g_1=g$) and dual-homodyne outcome $\beta$:
--
--   - **Output (25).** $|\psi_{out}(\beta)\rangle=\sqrt{\frac{1-\chi^2}{1+g^2}}\frac1{\sqrt\pi}e^{\frac12|\alpha-\beta|^2(\chi^2-1-\eta\chi^2)}\,D(g\sqrt\eta\chi\beta)\big(|0\rangle+g\sqrt\eta\chi(\alpha-\beta)|1\rangle\big)$, written with the Fock matrix of $D$ (only its columns $0$ and $1$ enter).
--   - **Success probability (26).** $P=\int_{\mathbb C}\langle\psi_{out}(\beta)|\psi_{out}(\beta)\rangle\,d^2\beta$, where $d^2\beta$ is Lebesgue measure on $\mathbb C\cong\mathbb R^2$.
--   - **Variance (28), normalised.** $V=\frac1P\int\langle\psi_{out}(\beta)|\hat X^2|\psi_{out}(\beta)\rangle d^2\beta-\Big(\frac1P\int\langle\psi_{out}(\beta)|\hat X|\psi_{out}(\beta)\rangle d^2\beta\Big)^2$ with $\hat X=a+a^\dagger$. This is the $\hat X$ variance of the averaged heralded state $\rho=\frac1P\int|\psi_{out}\rangle\langle\psi_{out}|d^2\beta$.
--
--   **Formalization Note** (28) as printed omits the factor $1/P$. Read literally, it depends on $\alpha$ and does not give (29). The normalised variance gives (29), and this is the variance theorem's declared correction.
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Appendix A, p. 7, eqs. (25), (26), (28)

import Mathlib
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock

/-!
# Output of the single-scissor protocol, success probability and variance

Dias, Ralph, arXiv:1611.02794v1, Appendix A, p. 7, eqs. (25), (26), (28).

* `psiOut α χ η g β = |ψ_out(β)⟩` (25), the unnormalised heralded output for the coherent input
  `|α⟩`, entanglement strength `χ`, transmission `η`, NLA gain `g` (`g₁ = g`) and dual-homodyne
  outcome `β`:
  `√((1−χ²)/(1+g²)) (1/√π) e^{½|α−β|²(χ²−1−ηχ²)} D(g√η χ β)(|0⟩ + g√η χ (α−β)|1⟩)`,
  written with the Fock matrix of `D` (only the columns `0`, `1` contribute).
* `successProb α χ η g = P = ∫_ℂ ⟨ψ_out(β)|ψ_out(β)⟩ d²β` (26); `d²β` is Lebesgue measure
  (`volume`) on `ℂ ≅ ℝ²`.
* `outVariance α χ η g = V`, the `X = a + a†` variance of the averaged heralded state
  `ρ = (1/P) ∫ |ψ_out(β)⟩⟨ψ_out(β)| d²β`:
  `V = (∫ ⟨X²⟩ d²β)/P − ((∫ ⟨X⟩ d²β)/P)²` (28) with the normalisation `1/P`.
-/

noncomputable section

open MeasureTheory

namespace DiasRalphCVRepeater

/-- The prefactor `√((1−χ²)/(1+g²)) (1/√π) e^{½|α−β|²(χ²−1−ηχ²)}` of (24)-(25). -/
def outPrefactor (α : ℂ) (χ η g : ℝ) (β : ℂ) : ℝ :=
  Real.sqrt ((1 - χ ^ 2) / (1 + g ^ 2)) * (1 / Real.sqrt Real.pi) *
    Real.exp ((1 / 2) * Complex.normSq (α - β) * (χ ^ 2 - 1 - η * χ ^ 2))

/-- The output state (25):
`⟨m|ψ_out(β)⟩ = K(β) (⟨m|D(z)|0⟩ + w ⟨m|D(z)|1⟩)` with `z = g√η χ β`, `w = g√η χ (α−β)`
and `K(β)` the prefactor `outPrefactor`. -/
def psiOut (α : ℂ) (χ η g : ℝ) (β : ℂ) : ℕ → ℂ :=
  fun m =>
    (outPrefactor α χ η g β : ℂ) *
      (QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix
          ((g * Real.sqrt η * χ : ℝ) * β) m 0 +
        ((g * Real.sqrt η * χ : ℝ) * (α - β)) *
          QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix
            ((g * Real.sqrt η * χ : ℝ) * β) m 1)

/-- The success probability (26): `P = ∫_ℂ ⟨ψ_out(β)|ψ_out(β)⟩ d²β`. -/
def successProb (α : ℂ) (χ η g : ℝ) : ℝ :=
  ∫ β : ℂ, normSq (psiOut α χ η g β)

/-- The output variance (28), normalised by `P`:
`V = (∫ ⟨ψ_out|X²|ψ_out⟩ d²β)/P − ((∫ ⟨ψ_out|X|ψ_out⟩ d²β)/P)²`. -/
def outVariance (α : ℂ) (χ η g : ℝ) : ℝ :=
  (∫ β : ℂ, x2Mean (psiOut α χ η g β)) / successProb α χ η g -
    ((∫ β : ℂ, xMean (psiOut α χ η g β)) / successProb α χ η g) ^ 2

end DiasRalphCVRepeater


