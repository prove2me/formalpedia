-- Prove2me | Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
-- name    : MeasSmoothPA_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:12.584018+00:00
-- url     : https://prove2.me/theorems/d127bbaa-8af8-529b-a463-a11327ddb475
-- title:
--   Classical, measured, Petz, sandwiched and smoothed divergences, Eqs. (8)-(17), (27), (36)-(37), (64), (A2), including Definition 1 ($D_2^{\varepsilon,\mathbb M}$)
-- statement:
--   Logarithms are natural; all divergences take values in $[-\infty,+\infty]$.
--
--   * **Classical Rényi divergence** (8): $D_\alpha(p\|q)=\frac1{\alpha-1}\log\sum_xp(x)^\alpha q(x)^{1-\alpha}$ for $\alpha\in(0,1)\cup(1,\infty)$, the sum over $p(x)>0$; a term with $q(x)=0<p(x)$ is $+\infty$ for $\alpha>1$ and $0$ for $\alpha<1$ (footnote 1). $Q_\alpha=\sum_xp(x)^\alpha q(x)^{1-\alpha}$.
--   * $D_{\max}(p\|q)=\log\inf\{\lambda\in\mathbb R_+\mid p\le\lambda q\}$ (13) and, for operators, $D_{\max}(A\|B)=\log\inf\{\lambda\in\mathbb R_+\mid A\le\lambda B\}$.
--   * $D_0(p\|q)=-\log\sum_{x:p(x)>0}q(x)$ (A2).
--   * **Trace smoothing** (16)-(17): $D^{\varepsilon,T}_\alpha(p\|q)=\operatorname{opt}\{D_\alpha(p'\|q)\mid\|p-p'\|_+\le\varepsilon,\ p'\ge0,\ \sum_xp'(x)\le1\}$, with $\operatorname{opt}=\inf$ for $\alpha>1$ and $\alpha=\max$, $\operatorname{opt}=\sup$ for $\alpha<1$ (here $\alpha=0$). In particular $D_2^{\varepsilon,T}$ is (36).
--   * **Measured quantities** (10), (27): $D^{\mathbb M}_\alpha(\rho\|\sigma)=\sup_{\mathcal M\in\mathbb M}D_\alpha(\mathcal M(\rho)\|\mathcal M(\sigma))$ and $D^{\varepsilon,\mathbb M}_\alpha(\rho\|\sigma)=\sup_{\mathcal M\in\mathbb M}D^{\varepsilon,T}_\alpha(\mathcal M(\rho)\|\mathcal M(\sigma))$ for $\alpha\in\{0,2,\max\}$, the supremum over every $n\in\mathbb N$ and every $n$-outcome measurement. **Definition 1** (37) is $D_2^{\varepsilon,\mathbb M}$. $Q_2^{\varepsilon,\mathbb M}=\exp D_2^{\varepsilon,\mathbb M}$, $Q_{\max}^{\varepsilon,\mathbb M}=\exp D_{\max}^{\varepsilon,\mathbb M}$.
--   * **Hypothesis testing relative entropy** (64): $D_H^\varepsilon(\rho\|\sigma)=-\log\inf\{\operatorname{Tr}M\sigma\mid0\le M\le\mathbb 1,\ \operatorname{Tr}(\mathbb 1-M)\rho\le\varepsilon\}$.
--   * **Petz and sandwiched Rényi divergences** (9): $\bar D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}\rho^\alpha\sigma^{1-\alpha}$, $\tilde D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}\big(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}}\big)^\alpha$, negative powers on the support, and $+\infty$ for $\alpha>1$ when $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$ (footnote 1).
--   * **Relative entropy and variance**: $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ ($+\infty$ off support), $V(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)^2-D(\rho\|\sigma)^2$.
--   * **Purified distance** (15): $F(\rho,\rho')=\|\sqrt\rho\sqrt{\rho'}\|_1^2$, $P(\rho,\rho')=\sqrt{1-F(\rho,\rho')}$, and $D^{\varepsilon,P}_{\max}(\rho\|\sigma)=\inf\{D_{\max}(\rho'\|\sigma)\mid P(\rho,\rho')\le\varepsilon,\ \rho'\ge0,\ \operatorname{Tr}\rho'\le1\}$.
--
--   **Formalization Note** Values in `EReal`, $Q$'s in `ℝ≥0∞` with `ENNReal.log 0 = -∞`, `ENNReal.log ∞ = ∞`; $\exp$ is `EReal.exp`. Classical (sub)distributions are vectors `ι → ℝ`. Matrix powers on the support are $x\mapsto x^s$ ($x\neq0$), $0\mapsto0$ by functional calculus; $\log\rho$ uses `Real.log` with $\log0=0$, i.e. the logarithm on the support. For $\alpha\in(0,1)$ the support convention of footnote 1 is automatic (positive powers, continuous in $\sigma$). The relative entropy variance is the trace formula, used only for $\rho_{XE}$ against $\mathbb 1_X\otimes\rho_E$, where supports are nested.
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Eqs. (8)-(13), (15)-(17) and footnote 1, pp. 6-8; Eq. (27) and Definition 1, Eqs. (36)-(37), pp. 12-13; Eq. (64), p. 19; Eq. (A2), p. 48; V(ρ‖σ), p. 38

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic

open Matrix
open scoped Kronecker ComplexOrder ENNReal NNReal

namespace MeasSmoothPA

/-!
# Classical, measured, Petz, sandwiched and smooth divergences

Regula and Tomamichel, arXiv:2603.04493v5, Section II.1 (Eqs. (8)-(13), (15)-(17), footnote 1,
pp. 6-8), Eqs. (27), (36)-(37) (Definition 1, pp. 12-13), Eq. (64) (p. 19), Eq. (A2) (p. 48), and
the relative entropy variance of Corollary 24 (p. 38).

Conventions.
* `log` and `exp` are natural (the paper's base is arbitrary; every statement is base invariant).
* Divergences take values in `EReal` (`±∞` allowed); trace quantities `Q` in `ℝ≥0∞`;
  `ENNReal.log : ℝ≥0∞ → EReal` has `log 0 = -∞`, `log ∞ = +∞`.
* A classical (sub)distribution on a finite alphabet `ι` is a vector `ι → ℝ`.
* Classical Rényi divergence (8) for `α ∈ (0,1) ∪ (1,∞)`:
  `D_α(p‖q) = (α-1)⁻¹ log Σ_x p(x)^α q(x)^{1-α}`, the sum over `p(x) > 0`; a term with `p(x) > 0`,
  `q(x) = 0` is `+∞` for `α > 1` and `0` for `α < 1` (footnote 1).
* `D_max(p‖q) = log inf{λ ≥ 0 | p ≤ λ q}` (13); `D_0(p‖q) = -log Σ_{p(x) > 0} q(x)` (A2).
* Trace smoothing (16)-(17): optimise over `p' ≥ 0`, `Σ p' ≤ 1`, `‖p - p'‖₊ ≤ ε`, by `inf` for
  `α > 1` and `max`, by `sup` for `α = 0`.
* Measured quantities (10), (27): the supremum over every `n ∈ ℕ` and every `n`-outcome POVM.
-/

section Classical

variable {ι : Type*} [Fintype ι]

/-- Classical `‖v‖₊ = ½|Σ_x v(x)| + ½ Σ_x |v(x)|` (Eq. (14) for diagonal operators). -/
noncomputable def cPlusNorm (v : ι → ℝ) : ℝ :=
  (1 / 2) * |∑ x, v x| + (1 / 2) * ∑ x, |v x|

/-- Classical `Q_α(p‖q) = Σ_{x : p(x) > 0} p(x)^α q(x)^{1-α}` with the support convention of
footnote 1 (`+∞` for a term with `q(x) = 0 < p(x)` when `α > 1`, `0` when `α < 1`). -/
noncomputable def cQ (α : ℝ) (p q : ι → ℝ) : ℝ≥0∞ :=
  ∑ x, if p x = 0 then 0 else
    if q x = 0 then (if 1 < α then ⊤ else 0) else ENNReal.ofReal (p x ^ α * q x ^ (1 - α))

/-- Classical Rényi divergence (8): `D_α(p‖q) = (α-1)⁻¹ log Q_α(p‖q)`, for `α ≠ 1`. -/
noncomputable def cD (α : ℝ) (p q : ι → ℝ) : EReal :=
  ((α - 1)⁻¹ : ℝ) * ENNReal.log (cQ α p q)

/-- Classical max-relative entropy (13): `D_max(p‖q) = log inf{λ ∈ ℝ₊ | p ≤ λ q}`
(`+∞` if no such `λ`). -/
noncomputable def cDmax (p q : ι → ℝ) : EReal :=
  ENNReal.log (⨅ (lam : ℝ≥0) (_ : ∀ x, p x ≤ (lam : ℝ) * q x), (lam : ℝ≥0∞))

/-- Classical order-0 Rényi divergence (A2): `D_0(p‖q) = -log Σ_{x : p(x) > 0} q(x)`. -/
noncomputable def cD0 (p q : ι → ℝ) : EReal :=
  - ENNReal.log (∑ x, if 0 < p x then ENNReal.ofReal (q x) else 0)

/-- The trace-smoothing set of (16): `p' ≥ 0`, `Σ p' ≤ 1`, `‖p - p'‖₊ ≤ ε`. -/
def smoothSet (ε : ℝ) (p : ι → ℝ) : Set (ι → ℝ) :=
  {p' | (∀ x, 0 ≤ p' x) ∧ ∑ x, p' x ≤ 1 ∧ cPlusNorm (p - p') ≤ ε}

/-- Trace-smoothed divergence with `opt = inf` (16)-(17), for orders `α > 1` and `max`. -/
noncomputable def cSmoothInf (F : (ι → ℝ) → (ι → ℝ) → EReal) (ε : ℝ) (p q : ι → ℝ) : EReal :=
  ⨅ p' ∈ smoothSet ε p, F p' q

/-- Trace-smoothed divergence with `opt = sup` (16)-(17), for orders `α < 1` (here `α = 0`). -/
noncomputable def cSmoothSup (F : (ι → ℝ) → (ι → ℝ) → EReal) (ε : ℝ) (p q : ι → ℝ) : EReal :=
  ⨆ p' ∈ smoothSet ε p, F p' q

/-- `D_2^{ε,T}(p‖q)` (36). -/
noncomputable def cD2T (ε : ℝ) (p q : ι → ℝ) : EReal := cSmoothInf (cD 2) ε p q

/-- `D_max^{ε,T}(p‖q)` (16) with `opt = inf`. -/
noncomputable def cDmaxT (ε : ℝ) (p q : ι → ℝ) : EReal := cSmoothInf cDmax ε p q

/-- `D_0^{ε,T}(p‖q)` (16) with `opt = sup`. -/
noncomputable def cD0T (ε : ℝ) (p q : ι → ℝ) : EReal := cSmoothSup cD0 ε p q

end Classical

section Measured

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The measured lift of a family of classical divergences, `sup_{ℳ ∈ 𝕄} F(ℳ(ρ)‖ℳ(σ))`, the
supremum over every `n ∈ ℕ` and every `n`-outcome POVM (Eqs. (10), (11), (27)). -/
noncomputable def measured (F : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → EReal)
    (ρ σ : Matrix d d ℂ) : EReal :=
  ⨆ (n : ℕ) (M : Fin n → Matrix d d ℂ) (_ : IsPOVM M), F n (measMap M ρ) (measMap M σ)

/-- Measured Rényi divergence `D_α^𝕄(ρ‖σ)` (10). -/
noncomputable def DαM (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  measured (fun _ => cD α) ρ σ

/-- Measured smooth collision divergence `D_2^{ε,𝕄}(ρ‖σ) = sup_ℳ D_2^{ε,T}(ℳ(ρ)‖ℳ(σ))`
(Definition 1, Eq. (37), p. 13). -/
noncomputable def D2εM (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  measured (fun _ => cD2T ε) ρ σ

/-- Measured smooth max-relative entropy `D_max^{ε,𝕄}(ρ‖σ) = sup_ℳ D_max^{ε,T}(ℳ(ρ)‖ℳ(σ))`
(Eq. (27) with `α = max`). -/
noncomputable def DmaxεM (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  measured (fun _ => cDmaxT ε) ρ σ

/-- Measured smooth Rényi divergence of order 0, `D_0^{ε,𝕄}(ρ‖σ) = sup_ℳ D_0^{ε,T}(ℳ(ρ)‖ℳ(σ))`
(Eq. (27) with `α = 0`, `opt = sup`; Lemma 8). -/
noncomputable def D0εM (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  measured (fun _ => cD0T ε) ρ σ

/-- `Q_2^{ε,𝕄}(ρ‖σ) = exp D_2^{ε,𝕄}(ρ‖σ)` (p. 13). -/
noncomputable def Q2εM (ε : ℝ) (ρ σ : Matrix d d ℂ) : ℝ≥0∞ := EReal.exp (D2εM ε ρ σ)

/-- `Q_max^{ε,𝕄}(ρ‖σ) = exp D_max^{ε,𝕄}(ρ‖σ)` (p. 7). -/
noncomputable def QmaxεM (ε : ℝ) (ρ σ : Matrix d d ℂ) : ℝ≥0∞ := EReal.exp (DmaxεM ε ρ σ)

/-- Max-relative entropy of self-adjoint operators (13): `D_max(A‖B) = log inf{λ ∈ ℝ₊ | A ≤ λB}`. -/
noncomputable def Dmax (A B : Matrix d d ℂ) : EReal :=
  ENNReal.log (⨅ (lam : ℝ≥0) (_ : (((lam : ℝ) : ℂ) • B - A).PosSemidef), (lam : ℝ≥0∞))

/-- Hypothesis testing relative entropy (64):
`D_H^ε(ρ‖σ) = -log inf{Tr Mσ | 0 ≤ M ≤ 𝟙, Tr(𝟙 - M)ρ ≤ ε}`. -/
noncomputable def DH (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  - ENNReal.log (⨅ (M : Matrix d d ℂ)
      (_ : M.PosSemidef ∧ (1 - M).PosSemidef ∧ ((1 - M) * ρ).trace.re ≤ ε),
      ENNReal.ofReal (M * σ).trace.re)

/-- Power of a self-adjoint operator taken on its support: eigenvalue `x ≠ 0 ↦ x ^ s`, `0 ↦ 0`
(footnote 1, p. 6; for `s < 0` the generalised inverse power). -/
noncomputable def mpow (s : ℝ) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x ^ s) A

/-- Support inclusion `supp ρ ⊆ supp σ` (ranges as subspaces of `ℂ^d`). -/
def SuppLE (ρ σ : Matrix d d ℂ) : Prop :=
  LinearMap.range ρ.mulVecLin ≤ LinearMap.range σ.mulVecLin

/-- Petz trace term `Q̄_α(ρ‖σ) = Tr ρ^α σ^{1-α}` (powers on the support). -/
noncomputable def petzQ (α : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (mpow α ρ * mpow (1 - α) σ).trace.re

open Classical in
/-- Petz–Rényi divergence (9) with footnote 1: `D̄_α(ρ‖σ) = (α-1)⁻¹ log Tr ρ^α σ^{1-α}`, and `+∞`
for `α > 1` when `supp ρ ⊄ supp σ`. Used for `α ∈ (0,1)` (Proposition 26). -/
noncomputable def petzD (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if 1 < α ∧ ¬ SuppLE ρ σ then ⊤
  else ((α - 1)⁻¹ : ℝ) * ENNReal.log (ENNReal.ofReal (petzQ α ρ σ))

/-- Sandwiched trace term `Q̃_α(ρ‖σ) = Tr (σ^{(1-α)/2α} ρ σ^{(1-α)/2α})^α`. -/
noncomputable def sandQ (α : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (mpow α (mpow ((1 - α) / (2 * α)) σ * ρ * mpow ((1 - α) / (2 * α)) σ)).trace.re

open Classical in
/-- Sandwiched Rényi divergence (9) with footnote 1:
`D̃_α(ρ‖σ) = (α-1)⁻¹ log Tr (σ^{(1-α)/2α} ρ σ^{(1-α)/2α})^α`, and `+∞` for `α > 1` when
`supp ρ ⊄ supp σ`. -/
noncomputable def sandD (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if 1 < α ∧ ¬ SuppLE ρ σ then ⊤
  else ((α - 1)⁻¹ : ℝ) * ENNReal.log (ENNReal.ofReal (sandQ α ρ σ))

/-- `log ρ - log σ` (logarithms on the supports, `Real.log 0 = 0`). -/
noncomputable def logDiff (ρ σ : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc Real.log ρ - cfc Real.log σ

/-- The trace formula `Tr ρ(log ρ - log σ)` of the relative entropy (real-valued). -/
noncomputable def relEntReal (ρ σ : Matrix d d ℂ) : ℝ :=
  (ρ * logDiff ρ σ).trace.re

open Classical in
/-- Umegaki relative entropy `D(ρ‖σ) = Tr ρ(log ρ - log σ)`, `+∞` if `supp ρ ⊄ supp σ` (p. 7). -/
noncomputable def relEnt (ρ σ : Matrix d d ℂ) : EReal :=
  if SuppLE ρ σ then (relEntReal ρ σ : EReal) else ⊤

/-- Relative entropy variance `V(ρ‖σ) = Tr ρ(log ρ - log σ)² - D(ρ‖σ)²` (Corollary 24, p. 38),
the trace formula (used where `supp ρ ⊆ supp σ`). -/
noncomputable def relVar (ρ σ : Matrix d d ℂ) : ℝ :=
  (ρ * (logDiff ρ σ * logDiff ρ σ)).trace.re - relEntReal ρ σ ^ 2

/-- Fidelity (15): `F(ρ, ρ') = ‖√ρ √ρ'‖₁²`. -/
noncomputable def fidelity (ρ ρ' : Matrix d d ℂ) : ℝ :=
  traceNorm (cfc Real.sqrt ρ * cfc Real.sqrt ρ') ^ 2

/-- Purified distance (15): `P(ρ, ρ') = √(1 - F(ρ, ρ'))`, used with `Tr ρ' ≤ Tr ρ = 1`. -/
noncomputable def purDist (ρ ρ' : Matrix d d ℂ) : ℝ :=
  Real.sqrt (1 - fidelity ρ ρ')

/-- Purified-distance smooth max-relative entropy (16)-(17):
`D_max^{ε,P}(ρ‖σ) = inf{D_max(ρ'‖σ) | P(ρ, ρ') ≤ ε, ρ' ≥ 0, Tr ρ' ≤ 1}`. -/
noncomputable def DmaxP (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  ⨅ (ρ' : Matrix d d ℂ) (_ : ρ'.PosSemidef ∧ ρ'.trace.re ≤ 1 ∧ purDist ρ ρ' ≤ ε), Dmax ρ' σ

end Measured

end MeasSmoothPA


