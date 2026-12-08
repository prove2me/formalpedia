-- Prove2me | Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
-- name    : TakeokaWildeNoise_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:41.102982+00:00
-- url     : https://prove2.me/theorems/f2f33893-b1af-51c3-99ea-d5b25df2c9f3
-- title:
--   Generalized divergences (8), $D$, $V$, $D^\varepsilon_H$ (15), Rényi divergences (17)-(18), fidelity and the quantum Fisher information (21)
-- statement:
--   Natural logarithms throughout; states are the published positive trace-class operators of trace one on $\ell^2(I)$.
--
--   1. A **generalized divergence** $D$ is one function $D(\rho\|\sigma)\in[0,\infty]$ for every Hilbert space $\ell^2(I)$ such that $D(\mathcal N(\rho)\|\mathcal N(\sigma))\le D(\rho\|\sigma)$ for every quantum channel $\mathcal N:\ell^2(I)\to\ell^2(J)$ and all states $\rho,\sigma$ (Eq. (8)). It is **additive** if $D(\rho_1\otimes\rho_2\|\sigma_1\otimes\sigma_2)=D(\rho_1\|\sigma_1)+D(\rho_2\|\sigma_2)$ for all states.
--   2. $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ is the published relative entropy ($+\infty$ off support).
--   3. With complete eigenbases $\rho=\sum_i\lambda_i|b_i\rangle\langle b_i|$, $\sigma=\sum_j\mu_j|c_j\rangle\langle c_j|$ and $w_{ij}=|\langle b_i,c_j\rangle|^2$: $V(\rho\|\sigma)=\operatorname{Tr}\rho[\log\rho-\log\sigma-D(\rho\|\sigma)]^2$ is the variance of $\log\lambda_i-\log\mu_j$ under $P_{ij}=\lambda_iw_{ij}$ ($+\infty$ on support failure or infinite second moment), and $\operatorname{Tr}\rho^\alpha\sigma^{1-\alpha}=\sum_{ij}\lambda_i^\alpha\mu_j^{1-\alpha}w_{ij}$ (a term with $\lambda_i,w_{ij}>0=\mu_j$ is $+\infty$ when $\alpha>1$).
--   4. $D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}\rho^\alpha\sigma^{1-\alpha}$ (17) and $\widetilde D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}(\rho^{1/2}\sigma^{(1-\alpha)/\alpha}\rho^{1/2})^\alpha=\frac{2\alpha}{\alpha-1}\log\|\rho^{1/2}\sigma^{(1-\alpha)/2\alpha}\|_{2\alpha}$ (18), for $\alpha\in(0,1)\cup(1,\infty)$, valued in $[0,\infty]$; for $\alpha>1$ the negative power of $\sigma$ is the monotone limit of $(\sigma+\varepsilon I)^{(1-\alpha)/\alpha}$ as $\varepsilon\downarrow0$.
--   5. $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2=(\operatorname{Tr}\sqrt{\sqrt\rho\sigma\sqrt\rho})^2$ and $-\log F\in[0,\infty]$ ($+\infty$ at $F=0$).
--   6. $D^\varepsilon_H(\rho\|\sigma)=-\log\inf\{\operatorname{Tr}\Lambda\sigma:0\le\Lambda\le I,\ \operatorname{Tr}\Lambda\rho\ge1-\varepsilon\}$ (15), the infimum in $[0,\infty]$, $-\log0=+\infty$.
--   7. $I_F(x;\{\rho_x\})=q$ means $\lim_{\delta\to0,\delta\ne0}8[1-\sqrt{F(\rho_x,\rho_{x+\delta})}]/\delta^2=q$ (21).
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, p. 3 (Eq. (8)), p. 4 (Eqs. (15)-(21)), p. 7 (Eq. (51))

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators

/-!
# Generalized divergences and the discrimination measures of the paper

Takeoka and Wilde, arXiv:1611.09165v1, p. 3 (Eq. (8)), p. 4 (Eqs. (15)-(21)), p. 7 (Eq. (51)).
Natural logarithms throughout.

* `GeneralizedDivergence`: a family `D_I(ρ‖σ) ∈ [0, ∞]`, one function for every Hilbert space
  `ℓ²(I)` (`I : Type` arbitrary), obeying the data-processing inequality (8)
  `D(N(ρ)‖N(σ)) ≤ D(ρ‖σ)` for every quantum channel `N : ℓ²(I) → ℓ²(J)` between any two systems
  and all states `ρ, σ`. Nothing else is assumed (values off states are irrelevant).
* `GeneralizedDivergence.IsAdditive`: `D(ρ₁ ⊗ ρ₂‖σ₁ ⊗ σ₂) = D(ρ₁‖σ₁) + D(ρ₂‖σ₂)` for all states.
* `relEnt ρ σ = D(ρ‖σ) = Tr ρ(log ρ − log σ) ∈ [0, ∞]`: the published
  `Frontier18.P01.generalizedRelativeEntropy` (Lindblad's form, `+∞` off support).
* Through complete eigenbases `ρ = ∑ᵢ λᵢ|bᵢ⟩⟨bᵢ|`, `σ = ∑ⱼ μⱼ|cⱼ⟩⟨cⱼ|` and the overlaps
  `wᵢⱼ = |⟨bᵢ, cⱼ⟩|²` (the Nussbaum–Szkoła pair `Pᵢⱼ = λᵢwᵢⱼ`, `Qᵢⱼ = μⱼwᵢⱼ`):
  `relEntVar ρ σ = V(ρ‖σ) = Tr ρ(log ρ − log σ − D(ρ‖σ))² = ∑ P L² − (∑ P L)²`,
  `L = log λᵢ − log μⱼ` (`+∞` if `ρ` has weight outside the support of `σ` or the second moment
  diverges), and the Petz quantity `Tr ρ^α σ^{1−α} = ∑ λᵢ^α μⱼ^{1−α} wᵢⱼ` of (17).
* `petzRenyi α ρ σ = D_α(ρ‖σ) = (α−1)⁻¹ log Tr ρ^α σ^{1−α}` (17), `α ∈ (0,1) ∪ (1,∞)`.
* `sandwichedRenyi α ρ σ = D̃_α(ρ‖σ) = 2α/(α−1) log ‖ρ^{1/2}σ^{(1−α)/2α}‖_{2α}`
  `= (α−1)⁻¹ log Tr (ρ^{1/2}σ^{(1−α)/α}ρ^{1/2})^α` (18); for `α > 1` the negative power of `σ` is
  the monotone limit `ε ↓ 0` of `(σ + εI)^{(1−α)/α}` (value `+∞` off support).
* `fidelity ρ σ = F(ρ, σ) = ‖√ρ√σ‖₁² = (Tr √(√ρ σ √ρ))²` (squared convention, p. 4), and
  `negLogFid ρ σ = −log F(ρ, σ) ∈ [0, ∞]` (`+∞` when `F = 0`).
* `hypTestRelEnt ε ρ σ = D^ε_H(ρ‖σ) = −log inf {Tr Λσ : 0 ≤ Λ ≤ I, Tr Λρ ≥ 1 − ε}` (15),
  `+∞` when the infimum is `0`.
* `HasQFI ρ x q`: the limit (21) `lim_{δ→0} 8[1 − √F(ρ_x, ρ_{x+δ})]/δ²` (two-sided, `δ ≠ 0`)
  exists and equals `q`.
-/

noncomputable section

open scoped ENNReal ComplexConjugate Topology
open Filter
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State productCoeff)
open QAlgorithms.Papers.Independent.Frontier18.P01
  (Channel generalizedRelativeEntropy IsPositive TraceOperatorLE)

namespace TakeokaWildeNoise

attribute [local instance] Classical.propDecidable

/-- A **generalized divergence** (Eq. (8), p. 3): one function `D : states × states → [0, ∞]` for
every Hilbert space `ℓ²(I)`, such that `D(N(ρ)‖N(σ)) ≤ D(ρ‖σ)` for every quantum channel
`N : ℓ²(I) → ℓ²(J)` (completely positive, trace preserving, between any two systems) and all
states `ρ, σ` on `ℓ²(I)`. -/
structure GeneralizedDivergence where
  /-- The divergence `D(ρ‖σ)` on `ℓ²(I)` (only its values on states matter). -/
  div : ∀ {I : Type}, Matrix I I ℂ → Matrix I I ℂ → ℝ≥0∞
  /-- The data-processing inequality (8). -/
  dataProcessing : ∀ {I J : Type} (N : Channel I J) (ρ σ : State I),
    div (N.val ρ.coefficients) (N.val σ.coefficients) ≤ div ρ.coefficients σ.coefficients

/-- `D` is **additive** on tensor products of states:
`D(ρ₁ ⊗ ρ₂‖σ₁ ⊗ σ₂) = D(ρ₁‖σ₁) + D(ρ₂‖σ₂)` (p. 3, before Eq. (12)). -/
def GeneralizedDivergence.IsAdditive (D : GeneralizedDivergence) : Prop :=
  ∀ {I K : Type} (ρ₁ σ₁ : State I) (ρ₂ σ₂ : State K),
    D.div (productCoeff ρ₁.coefficients ρ₂.coefficients)
        (productCoeff σ₁.coefficients σ₂.coefficients) =
      D.div ρ₁.coefficients σ₁.coefficients + D.div ρ₂.coefficients σ₂.coefficients

/-- Quantum relative entropy `D(ρ‖σ) = Tr ρ(log ρ − log σ) ∈ [0, ∞]` (natural log; `+∞` when the
support of `ρ` is not contained in that of `σ`): the published Lindblad relative entropy. -/
abbrev relEnt {I : Type} (ρ σ : Matrix I I ℂ) : ℝ≥0∞ := generalizedRelativeEntropy ρ σ

/-- Overlap `wᵢⱼ = |⟨bᵢ, cⱼ⟩|²` of two Hilbert bases. -/
def overlap {I : Type} (b c : HilbertBasis I ℂ (Hilbert I)) (i j : I) : ℝ :=
  ‖inner ℂ (b i) (c j)‖ ^ 2

/-- `V(ρ‖σ)` computed from complete eigenbases `(b, λ)` of `ρ` and `(c, μ)` of `σ`: with
`Pᵢⱼ = λᵢ wᵢⱼ` and `Lᵢⱼ = log λᵢ − log μⱼ`, the variance `∑ P L² − (∑ P L)²`; `+∞` if some
`Pᵢⱼ > 0` has `μⱼ = 0` (support failure) or `∑ P L² = ∞`. -/
def relEntVarOf {I : Type} (b : HilbertBasis I ℂ (Hilbert I)) (lam : I → ℝ)
    (c : HilbertBasis I ℂ (Hilbert I)) (mu : I → ℝ) : ℝ≥0∞ :=
  let P : I × I → ℝ := fun ij => lam ij.1 * overlap b c ij.1 ij.2
  let L : I × I → ℝ := fun ij => Real.log (lam ij.1) - Real.log (mu ij.2)
  if ∃ ij : I × I, 0 < P ij ∧ mu ij.2 = 0 then ⊤
  else
    let m2 : ℝ≥0∞ := ∑' ij, ENNReal.ofReal (P ij * L ij ^ 2)
    if m2 = ⊤ then ⊤ else ENNReal.ofReal (m2.toReal - (∑' ij, P ij * L ij) ^ 2)

/-- Quantum relative entropy variance `V(ρ‖σ) = Tr ρ[log ρ − log σ − D(ρ‖σ)]²` (p. 4 and
Eq. (51), p. 7), in `[0, ∞]`, through complete eigenbases of `ρ` and `σ` (every pair gives the
same value; `⊤` if one of them has none). -/
def relEntVar {I : Type} (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  ⨅ (b : HilbertBasis I ℂ (Hilbert I)) (lam : I → ℝ) (_ : IsEigenbasis ρ b lam)
    (c : HilbertBasis I ℂ (Hilbert I)) (mu : I → ℝ) (_ : IsEigenbasis σ c mu),
    relEntVarOf b lam c mu

/-- The Petz quantity `Tr ρ^α σ^{1−α} = ∑ᵢⱼ λᵢ^α μⱼ^{1−α} wᵢⱼ` from complete eigenbases; for
`α > 1` a term with `λᵢ > 0`, `wᵢⱼ > 0`, `μⱼ = 0` is `+∞` (support failure). -/
def petzQOf {I : Type} (α : ℝ) (b : HilbertBasis I ℂ (Hilbert I)) (lam : I → ℝ)
    (c : HilbertBasis I ℂ (Hilbert I)) (mu : I → ℝ) : ℝ≥0∞ :=
  ∑' ij : I × I,
    if 1 < α ∧ 0 < lam ij.1 ∧ mu ij.2 = 0 ∧ 0 < overlap b c ij.1 ij.2 then ⊤
    else ENNReal.ofReal (lam ij.1 ^ α * mu ij.2 ^ (1 - α) * overlap b c ij.1 ij.2)

/-- `(α − 1)⁻¹ log Q ∈ [0, ∞]`: for `α < 1` (then `Q ≤ 1` on states) the value is `+∞` at
`Q = 0`; for `α > 1` (then `Q ≥ 1`) it is `+∞` at `Q = +∞`. -/
def renyiOfQ (α : ℝ) (Q : ℝ≥0∞) : ℝ≥0∞ :=
  if α < 1 then (if Q = 0 then ⊤ else ENNReal.ofReal (Real.log Q.toReal / (α - 1)))
  else (if Q = ⊤ then ⊤ else ENNReal.ofReal (Real.log Q.toReal / (α - 1)))

/-- Petz–Rényi relative entropy `D_α(ρ‖σ) = (α−1)⁻¹ log Tr ρ^α σ^{1−α}` (Eq. (17), p. 4),
`α ∈ (0,1) ∪ (1,∞)`, in `[0, ∞]`. -/
def petzRenyi {I : Type} (α : ℝ) (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  ⨅ (b : HilbertBasis I ℂ (Hilbert I)) (lam : I → ℝ) (_ : IsEigenbasis ρ b lam)
    (c : HilbertBasis I ℂ (Hilbert I)) (mu : I → ℝ) (_ : IsEigenbasis σ c mu),
    renyiOfQ α (petzQOf α b lam c mu)

/-- The sandwiched quantity `Q̃_α(ρ‖σ) = Tr (ρ^{1/2}σ^{(1−α)/α}ρ^{1/2})^α = ‖ρ^{1/2}σ^{(1−α)/2α}‖_{2α}^{2α}`;
for `α > 1` the negative power `σ^{(1−α)/α}` is replaced by `(σ + εI)^{(1−α)/α}` and the
supremum over `ε > 0` (the monotone limit `ε ↓ 0`) is taken. -/
def sandwichedQ {I : Type} (α : ℝ) (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  if α < 1 then
    traceFun (fun x => x ^ α)
      (matMul (matMul (matFun Real.sqrt ρ) (matFun (fun x => x ^ ((1 - α) / α)) σ))
        (matFun Real.sqrt ρ))
  else
    ⨆ (ε : ℝ) (_ : 0 < ε), traceFun (fun x => x ^ α)
      (matMul (matMul (matFun Real.sqrt ρ)
          (matFun (fun x => x ^ ((1 - α) / α)) (σ + (ε : ℂ) • (1 : Matrix I I ℂ))))
        (matFun Real.sqrt ρ))

/-- Sandwiched Rényi relative entropy `D̃_α(ρ‖σ) = 2α/(α−1) log ‖ρ^{1/2}σ^{(1−α)/2α}‖_{2α}`
(Eq. (18), p. 4), `α ∈ (0,1) ∪ (1,∞)`, in `[0, ∞]`. -/
def sandwichedRenyi {I : Type} (α : ℝ) (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  renyiOfQ α (sandwichedQ α ρ σ)

/-- Quantum fidelity `F(ρ, σ) = ‖√ρ√σ‖₁² = (Tr √(√ρ σ √ρ))²` (squared convention, p. 4). -/
def fidelity {I : Type} (ρ σ : Matrix I I ℂ) : ℝ :=
  ((traceFun Real.sqrt (matMul (matMul (matFun Real.sqrt ρ) σ) (matFun Real.sqrt ρ))).toReal) ^ 2

/-- `−log F(ρ, σ) ∈ [0, ∞]`, `+∞` when `F(ρ, σ) = 0` (Eq. (20)). -/
def negLogFid {I : Type} (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  if fidelity ρ σ = 0 then ⊤ else ENNReal.ofReal (-Real.log (fidelity ρ σ))

/-- Hypothesis-testing relative entropy (Eq. (15), p. 4):
`D^ε_H(ρ‖σ) = −log inf_Λ Tr{Λσ}` over all operators `0 ≤ Λ ≤ I` with `Tr{Λρ} ≥ 1 − ε`; the
infimum is taken in `[0, ∞]` and `−log 0 = +∞`. -/
def hypTestRelEnt {I : Type} (ε : ℝ) (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  let t : ℝ≥0∞ := ⨅ (Λ : Matrix I I ℂ)
    (_ : IsPositive Λ ∧ TraceOperatorLE Λ 1 ∧ 1 - ε ≤ (traceMul Λ ρ).re),
    ENNReal.ofReal (traceMul Λ σ).re
  if t = 0 then ⊤ else ENNReal.ofReal (-Real.log t.toReal)

/-- The quantum Fisher information of the family `x ↦ ρ x` at `x` exists and equals `q`
(Eq. (21), p. 4): `lim_{δ→0, δ≠0} 8[1 − √F(ρ_x, ρ_{x+δ})]/δ² = q`. -/
def HasQFI {I : Type} (ρ : ℝ → Matrix I I ℂ) (x q : ℝ) : Prop :=
  Tendsto (fun δ : ℝ => 8 * (1 - Real.sqrt (fidelity (ρ x) (ρ (x + δ)))) / δ ^ 2)
    (𝓝[≠] 0) (𝓝 q)

end TakeokaWildeNoise


