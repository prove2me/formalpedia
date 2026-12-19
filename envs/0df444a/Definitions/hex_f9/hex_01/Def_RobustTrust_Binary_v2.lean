-- Prove2me | Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2
-- name    : RobustTrust_Binary_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T16:26:11.735906+00:00
-- url     : https://prove2.me/theorems/f901c5aa-9e7e-56d0-abcf-02927d52b73c
-- title:
--   Equations (8)–(9) and $\Psi_1,\Psi_2$ of the binary-state model, with correctly parenthesized integrals
-- statement:
--   Corrected forms of four objects of the binary-state model of Section 4 ($\tau$ the density of the adviser's posterior on $[0,1]$, $V=U''$, $\alpha$ the alignment probability, and $b=b(\underline\mu,\bar\mu)=\int_{\underline\mu}^{\bar\mu}xV(x)\,dx\big/\int_{\underline\mu}^{\bar\mu}V(x)\,dx$ the cutoff (7)).
--
--   1. **Equation (8)** (`eq8_v2`):
--   $$\frac{\alpha\int_0^{\underline\mu}\mu\,\tau(\mu)\,d\mu+(1-\alpha)\int_b^1\mu\,\tau(\mu)\,d\mu}{\alpha\int_0^{\underline\mu}\tau(\mu)\,d\mu+(1-\alpha)\int_b^1\tau(\mu)\,d\mu}=\underline\mu,$$
--   with a nonzero denominator.
--   2. **Equation (9)** (`eq9_v2`):
--   $$\frac{\alpha\int_{\bar\mu}^1\mu\,\tau(\mu)\,d\mu+(1-\alpha)\int_0^b\mu\,\tau(\mu)\,d\mu}{\alpha\int_{\bar\mu}^1\tau(\mu)\,d\mu+(1-\alpha)\int_0^b\tau(\mu)\,d\mu}=\bar\mu,$$
--   with a nonzero denominator.
--   3. $\Psi_1(\underline\mu,\bar\mu,\alpha)=\alpha\int_0^{\underline\mu}(\mu-\underline\mu)\tau(\mu)\,d\mu+(1-\alpha)\int_b^1(\mu-\underline\mu)\tau(\mu)\,d\mu$ (`psi1_v2`).
--   4. $\Psi_2(\underline\mu,\bar\mu,\alpha)=\alpha\int_{\bar\mu}^1(\mu-\bar\mu)\tau(\mu)\,d\mu+(1-\alpha)\int_0^b(\mu-\bar\mu)\tau(\mu)\,d\mu$ (`psi2_v2`).
--
--   The system (8)–(9) determines the trust region $[\underline\mu,\bar\mu]$ of Proposition 1 for $\alpha\in(1/2,1)$; $\Psi_1=\Psi_2=0$ is the same system with the denominators cleared, used in the proof.
--
--   **Formalization Note.** These replace `eq8`, `eq9`, `psi1`, `psi2` of `Def_RobustTrust_Binary`. There the integrals are not parenthesized, and since the body of a Lean integral extends as far to the right as possible, each sum of two integrals is parsed as a single nested integral, e.g. $\alpha\int_0^{\underline\mu}\big(\tau(x)+(1-\alpha)\int_b^1\tau\big)dx$. Here every integral is enclosed in parentheses; the cutoff `cutoffB` and all other objects are reused unchanged.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, equations (8)–(9), p. 26 (PDF 27); proof of Proposition 1 (Appendix A.6), p. 62 (PDF 63)

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary

open MeasureTheory ProbabilityTheory Set

/-!
# Equations (8)–(9) and `Ψ₁`, `Ψ₂` of the binary-state model, with the integrals parenthesized

Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 4, equations (8)–(9), p. 26
(PDF 27), and the proof of Proposition 1, p. 62 (PDF 63).

`RobustTrust.eq8`, `eq9`, `psi1` and `psi2` of `Def_RobustTrust_Binary` write sums of two
integrals without parentheses. The body of `∫ x in a..b, f x` extends as far to the right as
possible, so `α * ∫ x in 0..lo, dens x + (1 - α) * ∫ x in b..1, dens x` there denotes
`α ∫_0^{lo} (τ(x) + (1 − α) ∫_b^1 τ) dx` and not the paper's `α ∫_0^{lo} τ + (1 − α) ∫_b^1 τ`.
The definitions below are the same four objects with every integral enclosed in parentheses;
nothing else is changed. They reuse `cutoffB` from `Def_RobustTrust_Binary`.
-/

namespace RobustTrust

/-- Equation (8) (arXiv:2602.09490v3, p. 26 (PDF 27)), with `V = U''`, `dens = τ`, `b = b(μ̲, μ̄)`:
`[α ∫_0^{μ̲} μτ + (1−α) ∫_b^1 μτ] / [α ∫_0^{μ̲} τ + (1−α) ∫_b^1 τ] = μ̲`.

**Formalization Note.** The denominator is required to be nonzero (the quotient is otherwise
undefined). Each integral is parenthesized, so numerator and denominator are sums of two
integrals. -/
def eq8_v2 (V dens : ℝ → ℝ) (α lo hi : ℝ) : Prop :=
  (α * (∫ x in (0 : ℝ)..lo, dens x) + (1 - α) * (∫ x in (cutoffB V lo hi)..1, dens x)) ≠ 0 ∧
    (α * (∫ x in (0 : ℝ)..lo, x * dens x) +
        (1 - α) * (∫ x in (cutoffB V lo hi)..1, x * dens x)) /
      (α * (∫ x in (0 : ℝ)..lo, dens x) + (1 - α) * (∫ x in (cutoffB V lo hi)..1, dens x)) = lo

/-- Equation (9) (arXiv:2602.09490v3, p. 26 (PDF 27)):
`[α ∫_{μ̄}^1 μτ + (1−α) ∫_0^b μτ] / [α ∫_{μ̄}^1 τ + (1−α) ∫_0^b τ] = μ̄`, denominator nonzero.
Each integral is parenthesized. -/
def eq9_v2 (V dens : ℝ → ℝ) (α lo hi : ℝ) : Prop :=
  (α * (∫ x in hi..1, dens x) + (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V lo hi), dens x)) ≠ 0 ∧
    (α * (∫ x in hi..1, x * dens x) +
        (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V lo hi), x * dens x)) /
      (α * (∫ x in hi..1, dens x) + (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V lo hi), dens x)) = hi

/-- `Ψ₁(μ̲, μ̄, α) = α ∫_0^{μ̲} (μ − μ̲) τ(μ) dμ + (1 − α) ∫_{b(μ̲,μ̄)}^1 (μ − μ̲) τ(μ) dμ`
(arXiv:2602.09490v3, proof of Proposition 1, p. 62 (PDF 63)). Each integral is parenthesized. -/
noncomputable def psi1_v2 (V dens : ℝ → ℝ) (α lo hi : ℝ) : ℝ :=
  α * (∫ x in (0 : ℝ)..lo, (x - lo) * dens x) +
    (1 - α) * (∫ x in (cutoffB V lo hi)..1, (x - lo) * dens x)

/-- `Ψ₂(μ̲, μ̄, α) = α ∫_{μ̄}^1 (μ − μ̄) τ(μ) dμ + (1 − α) ∫_0^{b(μ̲,μ̄)} (μ − μ̄) τ(μ) dμ`
(arXiv:2602.09490v3, proof of Proposition 1, p. 62 (PDF 63)). Each integral is parenthesized. -/
noncomputable def psi2_v2 (V dens : ℝ → ℝ) (α lo hi : ℝ) : ℝ :=
  α * (∫ x in hi..1, (x - hi) * dens x) +
    (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V lo hi), (x - hi) * dens x)

end RobustTrust


