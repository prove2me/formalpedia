-- Prove2me | Definitions.hex_27.hex_9f.Def_AmortChanDiv_Divergences
-- name    : AmortChanDiv_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:02.398509+00:00
-- url     : https://prove2.me/theorems/279f9efe-1d51-554e-8b7f-d0fbcaaf5507
-- title:
--   Quantum divergences in bits: $D$, $D_\alpha$, $\widetilde D_\alpha$, $D_{\max}$, $D^\flat_\alpha$, $C$, $C^\flat$, $H_\alpha$, $c$, $B$, $h_2$
-- statement:
--   States are density matrices on a finite system ($\rho\ge0$, $\operatorname{Tr}\rho=1$). All logarithms are base two. Powers of a Hermitian matrix are taken on its support: `spow ρ 0` $=\Pi_\rho$ and negative powers are generalized inverses. Values are in $[-\infty,+\infty]$ (`EReal`).
--
--   * `relEnt` $D(\rho\|\sigma)=\operatorname{Tr}[\rho(\log\rho-\log\sigma)]$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, else $+\infty$ (5).
--   * `petz α` (Petz–Rényi, $\alpha\in[0,\infty)$): $D_1=D$; otherwise $\frac1{\alpha-1}\log\operatorname{Tr}[\rho^\alpha\sigma^{1-\alpha}]$, equal to $+\infty$ when $\alpha<1$ and the trace vanishes (orthogonality; at $\alpha=0$ this is $-\log\operatorname{Tr}[\Pi_\rho\sigma]$ of (7)) or when $\alpha>1$ and $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$ (6)-(8).
--   * `sandwiched α` ($\alpha\in(0,\infty)$): $\widetilde D_1=D$; otherwise $\frac1{\alpha-1}\log\operatorname{Tr}[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha]$, $+\infty$ for $\alpha<1$ when $\operatorname{Tr}[\rho\sigma]=0$ and for $\alpha>1$ without support inclusion (11)-(12).
--   * `dmax` $D_{\max}(\rho\|\sigma)=\inf\{\lambda:\rho\le2^\lambda\sigma\}$ (16), $\inf\emptyset=+\infty$.
--   * `logEuclid α` $D^\flat_\alpha$: $D^\flat_1=D$ (18); for $\alpha\ne1$ the limit $\varepsilon\to0^+$ of $\frac1{\alpha-1}\log\operatorname{Tr}\exp(\alpha\ln(\rho+\varepsilon I)+(1-\alpha)\ln(\sigma+\varepsilon I))$ (17).
--   * `chernoff` $C(\rho\|\sigma)=-\inf_{0\le\alpha\le1}\log\operatorname{Tr}[\rho^\alpha\sigma^{1-\alpha}]$ (9); `chernoffFlat` $C^\flat(\rho\|\sigma)=\sup_{0\le\alpha\le1}(1-\alpha)D^\flat_\alpha(\rho\|\sigma)$ (19).
--   * `hilbertDiv α` ($\alpha\ge1$): $H_\alpha=\frac\alpha{\alpha-1}\log\sup_{\alpha^{-1}I\le\Lambda\le I}\frac{\operatorname{Tr}[\Lambda\rho]}{\operatorname{Tr}[\Lambda\sigma]}$ (A1)-(A2), and $H_1=\frac1{2\ln2}\|\rho-\sigma\|_1$ (A3).
--   * `cDist` $c(\rho,\sigma)=\sqrt{1-F(\rho,\sigma)}$, `bures` $B(\rho\|\sigma)=\sqrt{2(1-\sqrt{F(\rho,\sigma)})}$ (A15), with the squared fidelity $F=\|\sqrt\rho\sqrt\sigma\|_1^2$ (published `fidelity`).
--   * `h2` $h_2(\varepsilon)=-\varepsilon\log\varepsilon-(1-\varepsilon)\log(1-\varepsilon)$ (Proposition 16), $0\log0=0$.
--
--   **Formalization Note.** The log-Euclidean limit is taken in `EReal` with `limUnder`; it exists by [41, Lemma 3.1], which the paper cites for it. The supremum in $H_\alpha$ is a real `sSup`; for states and $\alpha\ge1$ the set is nonempty ($\Lambda=I$) and bounded by $\alpha$. Orders outside the paper's ranges (negative $\alpha$ for $D_\alpha$, $\alpha\le0$ for $\widetilde D_\alpha$, $\alpha<1$ for $H_\alpha$) are never used.
-- source:
--   arXiv:1808.01498v2, Section II.B, (5)-(19), pp. 6-7; Appendix A, (A1)-(A3), (A15), pp. 47-48

import Mathlib
import Definitions.hex_67.hex_bd.Def_RegChannelRenyi_Divergence

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

open Classical

/-!
# State divergences in bits (Section II.B and Appendix A)

Wilde–Berta–Hirche–Kaur, *Amortized Channel Divergence for Asymptotic Quantum Channel
Discrimination*, arXiv:1808.01498v2, Section II.B, (5)-(19), pp. 6-7, and Appendix A, (A1)-(A3)
and (A15), pp. 47-48.

A system is a finite index type `d`; operators are `Matrix d d ℂ`; states satisfy the published
`RegChannelRenyi.IsDensity` (positive semidefinite, trace one). **All logarithms are base two**
(p. 6), except the explicit `ln` in `ln ρ` of (17) and in `1/(2 ln 2)` of (A3). Divergences take
values in `EReal`, with `+∞ = ⊤`; no divergence below takes the value `⊥` on states.

* `spow X p` is the power of a Hermitian matrix taken on its support (`0 ↦ 0` for every `p`), so
  `spow ρ 0 = Π_ρ` (the support projection of (7)) and negative powers are generalized inverses
  (p. 6, "inverses are to be understood as generalized inverses").
* `log2E x` is `log₂ x` in `EReal` with `log₂ 0 = −∞` (`x ≤ 0 ↦ ⊥`); `x < 0` never occurs below.
* `relEnt` is (5); `petz α` is (6)-(8) for `α ∈ [0, ∞)`; `sandwiched α` is (11)-(12) for
  `α ∈ (0, ∞)`; `dmax` is (16); `logEuclid α` is (17)-(18); `chernoff` is (9); `chernoffFlat` is
  (19); `hilbertDiv α` is (A1)-(A3) for `α ≥ 1`; `cDist` and `bures` are (A15); `h2` is the binary
  entropy of Proposition 16. Fidelity is the published `RegChannelRenyi.fidelity ρ σ = ‖√ρ√σ‖₁²`
  (squared, p. 6).
-/

namespace AmortChanDiv

open RegChannelRenyi

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `log₂ x` in `EReal`, with `log₂ 0 = −∞` (`x ≤ 0 ↦ ⊥`). -/
def log2E (x : ℝ) : EReal :=
  if x ≤ 0 then ⊥ else ((Real.logb 2 x : ℝ) : EReal)

/-- Power of a Hermitian matrix on its support: eigenvalue `0 ↦ 0`, `λ ↦ λ^p` otherwise. In
particular `spow ρ 0` is the support projection `Π_ρ` and `spow σ (−t)` is a generalized inverse
power. -/
def spow (X : Matrix d d ℂ) (p : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x ^ p) X

/-- Quantum relative entropy (5) in bits: `D(ρ‖σ) = Tr[ρ(log ρ − log σ)]` if
`supp ρ ⊆ supp σ`, else `+∞`. (`mlog` is the natural matrix logarithm on the support.) -/
def relEnt (ρ σ : Matrix d d ℂ) : EReal :=
  if SuppLE ρ σ then
    ((((ρ * (mlog ρ - mlog σ)).trace.re / Real.log 2 : ℝ)) : EReal)
  else ⊤

/-- The Petz quasi-entropy `Tr[ρ^α σ^{1−α}]` with powers on the support (`ρ^0 = Π_ρ`). -/
def petzQ (α : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (spow ρ α * spow σ (1 - α)).trace.re

/-- Petz–Rényi divergence (6)-(8), `α ∈ [0, ∞)`:
* `α = 1`: `D_1 = D` (8);
* `α ∈ [0,1)`: `(1/(α−1)) log Tr[ρ^α σ^{1−α}]`, and `+∞` if the trace vanishes (for `α ∈ (0,1)`
  exactly when `ρ` and `σ` are orthogonal in the Hilbert–Schmidt inner product; for `α = 0` this is
  `−log Tr[Π_ρ σ]` of (7) with `−log 0 = +∞`);
* `α > 1`: the same formula if `supp ρ ⊆ supp σ`, else `+∞`.
Negative `α` lies outside the paper's range and is never used. -/
def petz (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if α = 1 then relEnt ρ σ
  else if (α < 1 ∧ petzQ α ρ σ = 0) ∨ (1 < α ∧ ¬ SuppLE ρ σ) then ⊤
  else ((Real.logb 2 (petzQ α ρ σ) / (α - 1) : ℝ) : EReal)

/-- The sandwiched quasi-entropy `Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]`. -/
def sandQ (α : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (mpow (mpow σ ((1 - α) / (2 * α)) * ρ * mpow σ ((1 - α) / (2 * α))) α).trace.re

/-- Sandwiched Rényi divergence (11)-(12), `α ∈ (0, ∞)`:
* `α = 1`: `D̃_1 = D` (12);
* `α ∈ (0,1)`: `(1/(α−1)) log Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]` unless `ρ` and `σ` are orthogonal
  in the Hilbert–Schmidt inner product (`Tr[ρσ] = 0`), where it is `+∞`;
* `α > 1`: the same formula if `supp ρ ⊆ supp σ`, else `+∞`.
`D̃_{1/2} = −log F` (13). `α ≤ 0` lies outside the paper's range and is never used. -/
def sandwiched (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if α = 1 then relEnt ρ σ
  else if (α < 1 ∧ (ρ * σ).trace = 0) ∨ (1 < α ∧ ¬ SuppLE ρ σ) then ⊤
  else ((Real.logb 2 (sandQ α ρ σ) / (α - 1) : ℝ) : EReal)

/-- Max-relative entropy (16): `D_max(ρ‖σ) = inf{λ ∈ ℝ : ρ ≤ 2^λ σ}` (`inf ∅ = +∞`). -/
def dmax (ρ σ : Matrix d d ℂ) : EReal :=
  ⨅ (l : ℝ) (_ : (((2 : ℝ) ^ l) • σ - ρ).PosSemidef), (l : EReal)

/-- The log-Euclidean expression (17) for positive definite arguments:
`(1/(α−1)) log₂ Tr[exp(α ln ρ + (1−α) ln σ)]` (`ln` natural, `exp` the matrix exponential). -/
def logEuclidPD (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  ((Real.logb 2 ((cfc Real.exp (α • mlog ρ + (1 - α) • mlog σ)).trace.re) / (α - 1) : ℝ) : EReal)

/-- Log-Euclidean Rényi divergence (17)-(18): for `α ≠ 1` the limit
`lim_{ε→0⁺} D♭_α(ρ + εI ‖ σ + εI)` of (17) (taken in `EReal`; it exists by [41, Lemma 3.1]), and
`D♭_1 = D` (18). -/
def logEuclid (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if α = 1 then relEnt ρ σ
  else limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ => logEuclidPD α (ρ + ε • (1 : Matrix d d ℂ))
    (σ + ε • (1 : Matrix d d ℂ)))

/-- Chernoff divergence (9): `C(ρ‖σ) = −inf_{0≤α≤1} log₂ Tr[ρ^α σ^{1−α}]` (powers on the
support; `−log 0 = +∞`). -/
def chernoff (ρ σ : Matrix d d ℂ) : EReal :=
  -(⨅ (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1), log2E (petzQ α ρ σ))

/-- Log-Euclidean Chernoff distance (19): `C♭(ρ‖σ) = sup_{0≤α≤1} (1−α) D♭_α(ρ‖σ)`. -/
def chernoffFlat (ρ σ : Matrix d d ℂ) : EReal :=
  ⨆ (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1), (((1 - α : ℝ)) : EReal) * logEuclid α ρ σ

/-- `sup_α(ρ/σ) = sup_{α^{-1} I ≤ Λ ≤ I} Tr[Λρ]/Tr[Λσ]` (A2). For states and `α ≥ 1` the set is
nonempty (`Λ = I` gives `1`) and bounded above by `α` (`Tr[Λρ] ≤ 1`, `Tr[Λσ] ≥ α^{-1}`), so the
real supremum is the true one. -/
def supAlpha (α : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  sSup ((fun Λ : Matrix d d ℂ => (Λ * ρ).trace.re / (Λ * σ).trace.re) ''
    {Λ | (Λ - α⁻¹ • (1 : Matrix d d ℂ)).PosSemidef ∧ ((1 : Matrix d d ℂ) - Λ).PosSemidef})

/-- Hilbert α-divergence (A1), `α ≥ 1`: `H_α(ρ‖σ) = (α/(α−1)) log₂ sup_α(ρ/σ)` for `α > 1`, and at
`α = 1` its limit (A3), `H_1(ρ‖σ) = ‖ρ − σ‖₁/(2 ln 2)` (`traceNorm` is the published
`RegChannelRenyi.traceNorm`, `‖X‖₁ = Tr √(X†X)`). `α < 1` is outside the paper's range. -/
def hilbertDiv (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if α = 1 then ((traceNorm (ρ - σ) / (2 * Real.log 2) : ℝ) : EReal)
  else ((α / (α - 1) * Real.logb 2 (supAlpha α ρ σ) : ℝ) : EReal)

/-- c-distance (A15): `c(ρ,σ) = √(1 − F(ρ,σ))` with the squared fidelity `F = ‖√ρ√σ‖₁²`. -/
def cDist (ρ σ : Matrix d d ℂ) : EReal :=
  ((Real.sqrt (1 - fidelity ρ σ) : ℝ) : EReal)

/-- Bures distance (A15): `B(ρ‖σ) = √(2(1 − √F(ρ,σ)))`. -/
def bures (ρ σ : Matrix d d ℂ) : EReal :=
  ((Real.sqrt (2 * (1 - Real.sqrt (fidelity ρ σ))) : ℝ) : EReal)

/-- Binary entropy in bits, `h₂(ε) = −ε log₂ ε − (1−ε) log₂(1−ε)` (Proposition 16), with
`0 log 0 = 0` (Mathlib's `Real.logb 2 0 = 0`). -/
def h2 (ε : ℝ) : ℝ :=
  -ε * Real.logb 2 ε - (1 - ε) * Real.logb 2 (1 - ε)

end AmortChanDiv


