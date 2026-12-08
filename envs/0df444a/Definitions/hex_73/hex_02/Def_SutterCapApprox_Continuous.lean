-- Prove2me | Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
-- name    : SutterCapApprox_Continuous
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:25.43746+00:00
-- url     : https://prove2.me/theorems/7302a114-6764-5278-b78b-707c5bf48c7d
-- title:
--   Continuous-input cq channel: densities $D(R)$, $W^\star$, $I(p,\rho)$, (21)-(24), $G$, $G_\nu$, $p^\lambda_\nu$, $\gamma$, $L_f$, $T_1$, $T_2$, $\iota$, Algorithm 1 on (34)
-- statement:
--   Section 3 (pp. 10-16). The cq channel is $x\mapsto\rho_x$ with density-matrix values on the input alphabet $R$ (Section 3: $R\subseteq\mathbb R_{\ge0}$; Section 4 reuses the objects on $R\subset\mathbb R^{2N-2}$). Entropies in bits.
--
--   - $D(R)$: $p\ge0$ on $R$, integrable, $\int_Rp=1$. $W^\star p=\int_R\rho_xp(x)\,dx$. $I(p,\rho)=H(W^\star p)-\int_Rp(x)H(\rho_x)\,dx$.
--   - (22): $\sup\{I(p,\rho):p\in D(R),\langle p,s\rangle\le S\}$; (21): $\max\{H(\int_R\rho_x\,p(dx))-\langle p,H(\rho)\rangle:p\in P(R),\langle p,s\rangle\le S\}$ over Borel probability measures on $R$; (23): $\sup H(\sigma)-\langle p,H(\rho)\rangle$ s.t. $\sigma=W^\star p$, $\langle p,s\rangle=S$, $p\in D(R)$, $\sigma\in D(H)$.
--   - $G(\lambda)=\sup\{\langle p,W\lambda\rangle-\langle p,H(\rho)\rangle:\langle p,s\rangle=S,p\in D(R)\}$, $W\lambda(x)=\operatorname{tr}\rho_x\lambda$ (24).
--   - $G_\nu(\lambda)=\max\{\langle p,W\lambda-H(\rho)\rangle+\nu h(p)-\nu\log\upsilon:\langle p,s\rangle=S,p\in D(R)\}$, $h(p)=-\int_Rp\log p$, $\upsilon=\int_Rdx$ (27); $p^\lambda_\nu$ its maximizer (28); $\nabla G_\nu(\lambda)=\int_R\rho_xp^\lambda_\nu(x)\,dx$.
--   - $\gamma=\min_{x\in R}\min\operatorname{spec}\rho_x$ (Assumption 3.6); $L_f=L(M\log(\gamma^{-1}\vee e)+\sqrt M\log(\frac1{\gamma e}\vee e))$ (Lemma 3.10).
--   - Lemma 3.11's $T_1=L_f\upsilon+2L_fL_s\upsilon^2(\frac1{-\underline s}\vee\frac1{\bar s})$, $T_2=L_s\upsilon(\underline\mu\vee\bar\mu)$, $\underline\mu=\frac2{-\underline s}\log(\frac{2L_s\upsilon}{-\underline s}\vee1)$, $\bar\mu=\frac2{\bar s}\log(\frac{2L_s\upsilon}{\bar s}\vee1)$, $\underline s=-S+\min_Rs$, $\bar s=-S+\max_Rs$, and $\iota(\nu)=\nu(\log(T_1/\nu+T_2)+1)$ if $\nu<T_1/(1-T_2)$ or $T_2>1$, $\iota(\nu)=\nu$ otherwise.
--   - Algorithm 1 run on (34) with $g=\nabla F+\nabla G_\nu$, and $\hat p=\sum_{i=0}^k\frac{2(i+1)}{(k+1)(k+2)}p^{\lambda_i}_\nu$ (35).
--
--   **Formalization Note** Matrix integrals are entrywise. Optimal values (21)-(23) are $\mathrm{EReal}$ suprema; $G$, $G_\nu$ are real suprema, used only with a feasible budget. A density with $\int_Rp\log p=+\infty$ has $h(p)=-\infty$ and never attains (27), so $G_\nu$ is taken over densities with $p\log p$ integrable (Lean's integral of a non-integrable function is $0$, which would give such densities $h=0$). The unconstrained case is the cost $s=0$ with $S=0$. The condition $\nu<T_1/(1-T_2)$ is written $\nu(1-T_2)<T_1$ (same for $T_2<1$; for $T_2\ge1$ the first case applies in both readings). $p^\lambda_\nu$ is chosen among the maximizers (unique up to null sets, Proposition 3.15).
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Section 3, pp. 10-16, (18)-(29), (34)-(35); Assumptions 3.2, 3.6, 3.9; Lemmas 3.10-3.11

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms

set_option autoImplicit false

/-!
# The continuous-input cq channel, its dual and the smoothed dual (Section 3)

D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, *Efficient Approximation of Quantum
Channel Capacities*, arXiv:1407.8202v1, Section 3, pp. 10-16, (18)-(29), (34)-(35),
Assumptions 3.2, 3.6, 3.9, Lemma 3.10, Lemma 3.11.

The channel is a map `σ : X → Matrix (Fin M) (Fin M) ℂ` on a measure space `X` (Section 3:
`X = ℝ` with the input alphabet `R ⊆ ℝ_{≥0}`; Section 4 reuses the same objects on
`X = ℝ^{2N−2}`), with density-matrix values on the input alphabet `R`. Only the values on `R`
enter: integrals are over `R`.

* `D(R)` (p. 11): probability densities on `R` with respect to Lebesgue measure.
* `W⋆p = ∫_R ρ_x p(x) dx` (p. 11), computed entrywise.
* Differential entropy in bits `h(p) = −∫_R p log p` (p. 2). A density with
  `∫_R p log p = +∞` has `h(p) = −∞`; it never attains the supremum in (27), so (27) is taken
  over densities with `p log p` integrable on `R` (the Bochner integral of a non-integrable function
  is `0` in Lean, which would otherwise give such densities the wrong value `h(p) = 0`).
* The unconstrained case of Section 3 (Remarks 3.12, 3.17) is the cost `s = 0` with budget
  `S = 0`: then `⟨p, s⟩ = S` holds for every density.
-/

noncomputable section

namespace SutterCapApprox

open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

variable {X : Type} [MeasureSpace X] {M : ℕ}

/-- `p ∈ D(R)` (p. 11): `p ≥ 0` on `R`, integrable on `R`, `∫_R p(x) dx = 1`. -/
def IsDensityOn (R : Set X) (p : X → ℝ) : Prop :=
  (∀ x ∈ R, 0 ≤ p x) ∧ IntegrableOn p R ∧ ∫ x in R, p x = 1

/-- `W⋆p = ∫_R ρ_x p(x) dx` (p. 11), entrywise. -/
def wstar (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (p : X → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  fun i j => ∫ x in R, (p x : ℂ) * σ x i j

/-- `I(p, ρ) = H(W⋆p) − ⟨p, H(ρ)⟩ = H(∫_R ρ_x p(x) dx) − ∫_R p(x) H(ρ_x) dx` for a density `p`
((21)-(23), pp. 10-11), in bits. -/
def holevoDens (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (p : X → ℝ) : ℝ :=
  vnEntropy (wstar σ R p) - ∫ x in R, p x * vnEntropy (σ x)

/-- The value (22) (p. 11): `sup {I(p, ρ) : p ∈ D(R), ⟨p, s⟩ ≤ S}`, an `EReal` supremum
(`⊥` when no density meets the budget). -/
def capDens (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S : ℝ) : EReal :=
  ⨆ (p : X → ℝ) (_ : IsDensityOn R p ∧ ∫ x in R, s x * p x ≤ S),
    ((holevoDens σ R p : ℝ) : EReal)

/-- The value (21) (p. 10): `max {H(∫_R ρ_x p(dx)) − ⟨p, H(ρ)⟩ : p ∈ P(R), ⟨p, s⟩ ≤ S}` over
Borel probability measures `p` on `R` (probability measures on `X` carried by `R`), an `EReal`
supremum. -/
def capMeas (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ)
    (S : ℝ) : EReal :=
  ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ ∧ μ Rᶜ = 0 ∧ ∫ x, s x ∂μ ≤ S),
    ((vnEntropy (fun i j => ∫ x, σ x i j ∂μ) - ∫ x, vnEntropy (σ x) ∂μ : ℝ) : EReal)

/-- The densities `p ∈ D(R)` with `⟨p, s⟩ = ∫_R s p = S` ((23), (24), (27)). -/
def feasC (R : Set X) (s : X → ℝ) (S : ℝ) : Set (X → ℝ) :=
  {p | IsDensityOn R p ∧ ∫ x in R, s x * p x = S}

/-- The optimal value of (23) (p. 11): `sup H(σ) − ⟨p, H(ρ)⟩` over `σ = W⋆p`, `⟨p, s⟩ = S`,
`p ∈ D(R)`, `σ ∈ D(H)`, an `EReal` supremum. -/
def prog23 (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S : ℝ) : EReal :=
  ⨆ (p : X → ℝ) (_ : p ∈ feasC R s S) (τ : Matrix (Fin M) (Fin M) ℂ)
    (_ : τ = wstar σ R p ∧ SuperaddPerm.IsDensity τ),
    ((vnEntropy τ - ∫ x in R, p x * vnEntropy (σ x) : ℝ) : EReal)

/-- The continuous dual function `G(λ) = sup {⟨p, Wλ⟩ − ⟨p, H(ρ)⟩ : ⟨p, s⟩ = S, p ∈ D(R)}`
((24), p. 11), `Wλ(x) = tr ρ_xλ`. -/
def Gcont (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  sSup ((fun p => ∫ x in R, p x * ((σ x * lam).trace.re - vnEntropy (σ x))) '' feasC R s S)

/-- The differential entropy in bits `h(p) = −∫_R p(x) log p(x) dx` (p. 2). -/
def diffEnt (R : Set X) (p : X → ℝ) : ℝ :=
  -∫ x in R, p x * Real.logb 2 (p x)

/-- `p log p` is integrable on `R`, i.e. `h(p) > −∞`. -/
def FinEnt (R : Set X) (p : X → ℝ) : Prop :=
  IntegrableOn (fun x => p x * Real.log (p x)) R

/-- The objective of (27) (p. 12): `⟨p, Wλ − H(ρ)⟩ + ν h(p) − ν log υ`, `υ = ∫_R dx`. -/
def smoothObjC (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (p : X → ℝ) : ℝ :=
  (∫ x in R, p x * ((σ x * lam).trace.re - vnEntropy (σ x))) + ν * diffEnt R p
    - ν * Real.logb 2 (volume R).toReal

/-- The smoothed continuous dual `G_ν(λ)` ((27), p. 12): the supremum of `smoothObjC` over the
densities with `⟨p, s⟩ = S` and `h(p) > −∞`. -/
def GnuC (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  sSup (smoothObjC σ R ν lam '' {p | p ∈ feasC R s S ∧ FinEnt R p})

/-- `p` is a maximizer of (27). -/
def IsSmoothMaximizerC (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (p : X → ℝ) : Prop :=
  p ∈ feasC R s S ∧ FinEnt R p ∧
    ∀ q, q ∈ feasC R s S → FinEnt R q → smoothObjC σ R ν lam q ≤ smoothObjC σ R ν lam p

/-- The optimizer `p^λ_ν` of (27) ((28), p. 12), chosen among the maximizers (it is unique up to
null sets by Proposition 3.15). -/
def pnuC (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : X → ℝ :=
  Classical.epsilon (IsSmoothMaximizerC σ R s S ν lam)

/-- `∇G_ν(λ) = ∫_R ρ_x p^λ_ν(x) dx = W⋆ p^λ_ν` (Proposition 3.15, p. 14). -/
def gradGnuC (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  wstar σ R (pnuC σ R s S ν lam)

/-- Assumption 3.6 (p. 12): `γ := min_{x ∈ R} min spec(ρ_x)`. -/
def gammaR (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) : ℝ :=
  sInf ((fun x => minEig (σ x)) '' R)

/-- `min_{x ∈ R} s(x)` (Lemma 3.11, p. 13). -/
def sMinOn (s : X → ℝ) (R : Set X) : ℝ := sInf (s '' R)

/-- `max_{x ∈ R} s(x)` (Lemma 3.11, p. 13). -/
def sMaxOn (s : X → ℝ) (R : Set X) : ℝ := sSup (s '' R)

/-- `L_f = L (M log(γ⁻¹ ∨ e) + √M log(1/(γe) ∨ e))` (Lemma 3.10, p. 13). -/
def lipF (M : ℕ) (γ L : ℝ) : ℝ :=
  L * ((M : ℝ) * Real.logb 2 (max γ⁻¹ (Real.exp 1))
    + Real.sqrt M * Real.logb 2 (max (1 / (γ * Real.exp 1)) (Real.exp 1)))

/-- `µ̲ = (2/(−s̲)) log(2 L_s υ/(−s̲) ∨ 1)` (Lemma 3.11, p. 13). -/
def muLow (Ls υ sl : ℝ) : ℝ :=
  (2 / -sl) * Real.logb 2 (max (2 * Ls * υ / -sl) 1)

/-- `µ̄ = (2/s̄) log(2 L_s υ/s̄ ∨ 1)` (Lemma 3.11, p. 13). -/
def muHigh (Ls υ sh : ℝ) : ℝ :=
  (2 / sh) * Real.logb 2 (max (2 * Ls * υ / sh) 1)

/-- `T₁ = L_f υ + 2 L_f L_s υ² (1/(−s̲) ∨ 1/s̄)` (Lemma 3.11, p. 13). -/
def T1con (Lf Ls υ sl sh : ℝ) : ℝ :=
  Lf * υ + 2 * Lf * Ls * υ ^ 2 * max (1 / -sl) (1 / sh)

/-- `T₂ = L_s υ (µ̲ ∨ µ̄)` (Lemma 3.11, p. 13). -/
def T2con (Ls υ sl sh : ℝ) : ℝ :=
  Ls * υ * max (muLow Ls υ sl) (muHigh Ls υ sh)

/-- The function `ι` of Lemma 3.11 (p. 13): `ν (log(T₁/ν + T₂) + 1)` if `ν < T₁/(1 − T₂)` or
`T₂ > 1`, and `ν` otherwise. The condition `ν < T₁/(1 − T₂)` is written `ν (1 − T₂) < T₁`, its
meaning for `T₂ < 1` (for `T₂ ≥ 1` the first case applies in both readings when `T₁ > 0`). -/
def iota (T1 T2 ν : ℝ) : ℝ :=
  if ν * (1 - T2) < T1 ∨ 1 < T2 then ν * (Real.logb 2 (T1 / ν + T2) + 1) else ν

/-- Algorithm 1 run on (34): gradient `∇F + ∇G_ν` with the continuous `∇G_ν`, `L_ν = 2 + 1/ν`. -/
def contLam (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (m : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  alg1Lam (fun lam => gradF lam + gradGnuC σ R s S ν lam) (2 + 1 / ν) r lam0 m

/-- `λ̂ = y_k` of (35). -/
def contLamHat (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  alg1Y (fun lam => gradF lam + gradGnuC σ R s S ν lam) (2 + 1 / ν) r lam0 k

/-- `p̂ = ∑_{i=0}^k (2(i+1)/((k+1)(k+2))) p^{λ_i}_ν` of (35) (printed upper limit `n` read `k`). -/
def contPHat (σ : X → Matrix (Fin M) (Fin M) ℂ) (R : Set X) (s : X → ℝ) (S ν r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) : X → ℝ :=
  ∑ i ∈ Finset.range (k + 1), avgWeight k i • pnuC σ R s S ν (contLam σ R s S ν r lam0 i)

end SutterCapApprox


