-- Prove2me | Definitions.hex_d0.hex_ea.Def_QNonlinSingle_LowerBound
-- name    : QNonlinSingle_LowerBound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:47.356752+00:00
-- url     : https://prove2.me/theorems/d0ea7485-18bb-5ffb-ab47-6bea04c72b07
-- title:
--   Single-basis protocols, eigenvalue templates, Gaussian weighted ensembles and total variation
-- statement:
--   A measurement basis $\mathcal B=\{|u_i\rangle\}$ of $\mathbb C^d$ is the column set of a unitary $V$, so $\langle u_i|\sigma|u_i\rangle=(V^\dagger\sigma V)_{ii}$.
--
--   - `basisStringProb ρ V y` $=\prod_{\ell=1}^N\langle u_{y_\ell}|\rho|u_{y_\ell}\rangle$ (S191).
--   - `singleBasisSuccess ν est ρ t ε`: the probability that $|\hat p_t-\operatorname{tr}(\rho^t)|\le\varepsilon$ when the basis is drawn from $\nu$ (independently of $\rho$), $N$ copies are measured in it, and the estimate has law `est V y` given the basis and the outcome string (arbitrary randomized post-processing): $\int\sum_y\Pr(y\mid\rho,V)\,\mathrm{est}(V,y)\{x:|x-p_t|\le\varepsilon\}\,d\nu(V)$.
--   - `template t b j` $=\lambda^{(b)}_j=(1+\cos((2j+b)\pi/t))/t$, $j=0..t-1$, $b\in\{0,1\}$; `templateMoment t b k` $=p^{(b)}_k=\sum_j(\lambda^{(b)}_j)^k$ (S193).
--   - `gaussLaw d t`: $d\times t$ matrices $G$ with i.i.d. standard complex Gaussian entries (density $\pi^{-dt}e^{-\operatorname{tr}G^\dagger G}$); `hardS b G` $=S_b=G\Lambda_bG^\dagger/d$, `hardZ` $=Z_b=\operatorname{tr}S_b$, `hardSigma` $=\sigma_b=S_b/Z_b$, `hardC` $=C_{b,N}=\mathbb E_GZ_b^N$ (S202); `weightedLaw d t b N` $=\widetilde{\Pr}_{b,N}$, density $Z_b(G)^Ng(G)/C_{b,N}$ (the ensemble $\mathcal E^{(d)}_{b,N}$, (S203)).
--   - `hardOutcomeProb t V b N y` $=P^{\mathcal B}_{b,N}(y)=\widetilde{\mathbb E}_{b,N}\prod_\ell\langle u_{y_\ell}|\sigma_b|u_{y_\ell}\rangle$ (S192); `tvDist P Q` $=\sup_A|P(A)-Q(A)|$ over events $A$ of a finite set.
-- source:
--   arXiv:2605.09958v2, SM Sec. S10, (S191)–(S193), (S202)–(S203), pp. 39–42 (PDF 49–52)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic

open MeasureTheory Matrix

noncomputable section

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-! The single-basis lower bound (arXiv:2605.09958v2, SM Sec. S10, PDF 49–55). A
measurement basis `ℬ = {|u_i⟩}` of `ℂ^d` is the column set of a unitary `V`, so
`⟨u_i|σ|u_i⟩ = (V† σ V)_{ii}`. -/

/-- Probability (S191) of the ordered outcome string `y ∈ [d]^N` when `N` copies of `ρ` are
measured in the basis given by the columns of `V`: `Π_ℓ ⟨u_{y_ℓ}|ρ|u_{y_ℓ}⟩`. -/
def basisStringProb {d N : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (V : U d) (y : Fin N → Fin d) :
    ℝ :=
  ∏ l, ((star (V : Matrix (Fin d) (Fin d) ℂ) * ρ * (V : Matrix (Fin d) (Fin d) ℂ))
    (y l) (y l)).re

/-- Success probability of a single-basis protocol on the state `ρ`: the basis is drawn from
`ν` independently of `ρ`, the outcomes `y` follow (S191), and the (randomized) estimator returns
a value with law `est V y`; success means `|p̂_t − tr(ρ^t)| ≤ ε`. -/
def singleBasisSuccess {d N : ℕ} (ν : Measure (U d)) (est : U d → (Fin N → Fin d) → Measure ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (ε : ℝ) : ENNReal :=
  ∫⁻ V, ∑ y : Fin N → Fin d, ENNReal.ofReal (basisStringProb ρ V y) *
    est V y {x | |x - moment ρ t| ≤ ε} ∂ν

/-- The eigenvalue templates (S193): `λ^{(b)}_j = (1 + cos((2j+b)π/t))/t`, `j = 0, …, t−1`. -/
def template (t : ℕ) (b : Fin 2) (j : Fin t) : ℝ :=
  (1 + Real.cos ((2 * (j : ℝ) + (b : ℕ)) * Real.pi / t)) / t

/-- Power sums `p^{(b)}_k = Σ_j (λ^{(b)}_j)^k` (S193). -/
def templateMoment (t : ℕ) (b : Fin 2) (k : ℕ) : ℝ :=
  ∑ j : Fin t, template t b j ^ k

/-- The standard complex Gaussian law of a `d × t` matrix `G` (entries i.i.d. with density
`π^{-1} e^{-|z|²}`): density `g(G) = π^{-dt} e^{-tr(G†G)}` w.r.t. Lebesgue measure. -/
def gaussLaw (d t : ℕ) : Measure (Fin d → Fin t → ℂ) :=
  volume.withDensity fun G =>
    ENNReal.ofReal ((Real.pi ^ (d * t))⁻¹ * Real.exp (-∑ i, ∑ a, ‖G i a‖ ^ 2))

/-- `S_b = G Λ_b G† / d` (S202). -/
def hardS {d t : ℕ} (b : Fin 2) (G : Fin d → Fin t → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ))⁻¹ • (Matrix.of G * Matrix.diagonal (fun a => (template t b a : ℂ)) *
    (Matrix.of G)ᴴ)

/-- `Z_b = tr(S_b)` (S202). -/
def hardZ {d t : ℕ} (b : Fin 2) (G : Fin d → Fin t → ℂ) : ℝ := (hardS b G).trace.re

/-- `σ_b = S_b / Z_b` (S202). -/
def hardSigma {d t : ℕ} (b : Fin 2) (G : Fin d → Fin t → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((hardZ b G : ℂ))⁻¹ • hardS b G

/-- `C_{b,N} = E_G[Z_b^N]` under the Gaussian law. -/
def hardC (d t : ℕ) (b : Fin 2) (N : ℕ) : ℝ := ∫ G, hardZ b G ^ N ∂(gaussLaw d t)

/-- The weighted law `P̃r_{b,N}` of `G` defining the ensemble `ℰ^{(d)}_{b,N}`: density
`Z_b(G)^N g(G) / C_{b,N}`. -/
def weightedLaw (d t : ℕ) (b : Fin 2) (N : ℕ) : Measure (Fin d → Fin t → ℂ) :=
  (gaussLaw d t).withDensity fun G => ENNReal.ofReal (hardZ b G ^ N / hardC d t b N)

/-- `P^ℬ_{b,N}(y) = E_{σ ∼ ℰ^{(d)}_{b,N}} Π_ℓ ⟨u_{y_ℓ}|σ|u_{y_ℓ}⟩` (S192), `ℬ` the columns of `V`. -/
def hardOutcomeProb {d : ℕ} (t : ℕ) (V : U d) (b : Fin 2) (N : ℕ) (y : Fin N → Fin d) : ℝ :=
  ∫ G, basisStringProb (hardSigma (t := t) b G) V y ∂(weightedLaw d t b N)

/-- Total-variation distance `TV(P, Q) = sup_A |P(A) − Q(A)|` of two distributions on a
finite set, given by their probability mass functions. -/
def tvDist {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ⨆ A : Finset Ω, |∑ y ∈ A, P y - ∑ y ∈ A, Q y|

end QNonlinSingle


