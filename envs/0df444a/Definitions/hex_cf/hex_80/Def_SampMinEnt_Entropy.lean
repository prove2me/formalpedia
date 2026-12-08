-- Prove2me | Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
-- name    : SampMinEnt_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:43.084572+00:00
-- url     : https://prove2.me/theorems/cf80946a-2600-568b-9985-33d298fcb657
-- title:
--   $H(A|B)_{\rho/\sigma}$, $H(A|B)_\rho$, $H(\emptyset|B)_{\rho/\sigma}$, $H_{\min}$, $H^\varepsilon_{\min}$, $R^\varepsilon_{\min}$, $h_{\min}$, $h^\varepsilon_{\min}$
-- statement:
--   All entropies take values in $\mathbb R\cup\{+\infty\}$ (Lean `EReal`), logarithms are binary (footnote 15).
--
--   - Conditional operator (23): $\rho_{AB}/\sigma_B:=\sigma_B^{-1/2}\rho_{AB}\sigma_B^{-1/2}$ with the generalised inverse.
--   - $H(A|B)_{\rho/\sigma}:=-\log\lambda_{\max}(\rho_{AB}/\sigma_B)$, and $+\infty$ when $\rho_{AB}=0$ (p. 17). $\sigma_B$ is any nonnegative operator (not necessarily normalised). It is meaningful when $\operatorname{supp}\rho_B\subseteq\operatorname{supp}\sigma_B$ (footnote 14); every theorem that uses it assumes this.
--   - $H(A|B)_\rho:=H(A|B)_{\rho/\rho}$ (conditioning on $\rho_B$).
--   - $H(\emptyset|B)_{\rho/\sigma}:=-\log\min\{\lambda:\sigma_B^{-1/2}\rho_B\sigma_B^{-1/2}\le\lambda\,\mathrm{id}\}$, $+\infty$ at $\rho_B=0$.
--   - $H_{\min}(A|B)_\rho:=\sup_{\sigma_B}H(A|B)_{\rho/\sigma}$ over states $\sigma_B$ (nonnegative, trace one) with $\operatorname{supp}\sigma_B\supseteq\operatorname{supp}\rho_B$ (25).
--   - $H^\varepsilon_{\min}(A|B)_\rho:=\sup H_{\min}(A|B)_{\bar\rho}$ over $\bar\rho_{AB}\ge0$ with $\operatorname{tr}\bar\rho\le1$ and $\|\bar\rho-\rho\|\le\varepsilon$ in the **unhalved** trace norm (p. 17).
--   - $R^\varepsilon_{\min}(A|B)_\rho:=H^\varepsilon_{\min}(A|B)_\rho/H_0(A)$, $H_0(A)=\log|A|$ (8).
--   - $h_{\min}(A|B)_\rho:=\sup H(A|B)_{\rho/\sigma}$ over states $\sigma_B\ge\rho_B$; $h^\varepsilon_{\min}$ the same smoothing of $h_{\min}$ (p. 40).
--
--   **Formalization Note** Suprema are `sSup` in `EReal` (a complete lattice). The smoothing ball always contains $\rho$ when $\rho$ is subnormalised, and contains $0$ (value $+\infty$) when $\operatorname{tr}\rho\le\varepsilon$. The rate multiplies by the real $H_0(A)^{-1}$; for $|A|=1$ this is $0$, and every statement using a rate assumes $|X|\ge2$. If $\operatorname{supp}\rho_B\not\subseteq\operatorname{supp}\sigma_B$, $H(A|B)_{\rho/\sigma}$ is computed on the generalised inverse and has no meaning in the paper; no statement uses that case. $H_{\min}$ of an operator on an empty conditioning system would be $\sup\emptyset=-\infty$; no statement reaches it (states force nonempty systems).
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Section 5.2, pp. 16-17, (23), (25), (26); (8), p. 8; Section 6.5, p. 40

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Section 5.2, pp. 16-17: "ρ_AB/σ_B := σ_B^{−1/2} ρ_AB σ_B^{−1/2}
(23) … We define the quantity H(A|B)_{ρ/σ} as minus the logarithm of the maximal eigenvalue of
this conditional operator, that is H(A|B)_{ρ/σ} := −log λ_max(ρ_AB/σ_B). … Maximising this quantity
over all nonnegative trace-one operators σ_B whose support contains the support of ρ_B gives the
min-entropy of A given B, H_min(A|B)_ρ := sup_{σ_B} H(A|B)_{ρ/σ} (25). … H(A|B)_ρ := H(A|B)_{ρ/ρ},
H(∅|B)_{ρ/σ} := −log min{λ : ρ_B/σ_B ≤ λ · id} … where ρ_AB = 0 … we formally set
H(A|B)_ρ = ∞, H(A|B)_{ρ/σ} = ∞. … H^ε_min(A|B)_ρ = sup_{ρ̄_AB : ‖ρ̄_AB − ρ_AB‖ ≤ ε, tr(ρ̄_AB) ≤ 1}
H_min(A|B)_ρ̄ … (Here ‖A‖ = tr √(A†A) is the L1-norm.)"; footnote 15: logarithms are binary;
p. 8, (8): R^ε_min(A|B)_ρ := H^ε_min(A|B)_ρ / H_0(A), H_0(A) = log|A|; p. 40: h_min(A|B)_ρ =
sup_{σ_B ≥ ρ_B} H(A|B)_{ρ/σ}, h^ε_min(A|B)_ρ = sup_{ρ̄_AB : ‖ρ̄_AB − ρ_AB‖ ≤ ε, tr(ρ̄_AB) ≤ 1}
h_min(A|B)_ρ̄.

Entropies take values in `EReal`; they are never `⊥` and are `⊤` exactly at the zero operator
(the paper's `+∞` convention).
-/

namespace SampMinEnt

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The conditional operator `ρ_AB/σ_B := σ_B^{−1/2} ρ_AB σ_B^{−1/2}` (23), with `σ_B^{−1/2}`
built from the generalised inverse and identities on `A` omitted. -/
noncomputable def condOp (ρ : Matrix (a × b) (a × b) ℂ) (σ : Matrix b b ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  idTensor (a := a) (invSqrt σ) * ρ * idTensor (a := a) (invSqrt σ)

/-- `−log₂ t` as an extended real. -/
noncomputable def negLog2 (t : ℝ) : EReal := ((-Real.logb 2 t : ℝ) : EReal)

/-- `H(A|B)_{ρ/σ} := −log₂ λ_max(ρ_AB/σ_B)`, and `+∞` when `ρ_AB = 0` (pp. 16-17). Meaningful
under the standing assumption `supp ρ_B ⊆ supp σ_B` (footnote 14), which every statement using
it carries as a hypothesis. `σ_B` is any nonnegative operator, not necessarily normalised. -/
noncomputable def condEnt (ρ : Matrix (a × b) (a × b) ℂ) (σ : Matrix b b ℂ) : EReal :=
  if ρ = 0 then ⊤ else negLog2 (lamMax (condOp ρ σ))

/-- `H(A|B)_ρ := H(A|B)_{ρ/ρ}`, conditioning on the operator's own marginal `ρ_B` (p. 17). -/
noncomputable def condEntSelf (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  condEnt ρ (ptraceLeft ρ)

/-- `H(∅|B)_{ρ/σ} := −log₂ min{λ : σ_B^{−1/2} ρ_B σ_B^{−1/2} ≤ λ · id}` for an operator `ρ_B` on
`B` alone, and `+∞` when `ρ_B = 0` (p. 17). -/
noncomputable def emptyEnt (ρ σ : Matrix b b ℂ) : EReal :=
  if ρ = 0 then ⊤ else negLog2 (lamMax (invSqrt σ * ρ * invSqrt σ))

/-- The min-entropy `H_min(A|B)_ρ := sup_{σ_B} H(A|B)_{ρ/σ}` (25), over nonnegative trace-one
`σ_B` whose support contains the support of `ρ_B`. -/
noncomputable def Hmin (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ σ : Matrix b b ℂ, IsDensity σ ∧ SuppLE (ptraceLeft ρ) σ ∧ h = condEnt ρ σ}

/-- The `ε`-smooth min-entropy `H^ε_min(A|B)_ρ` (p. 17): the supremum of `H_min(A|B)_ρ̄` over
nonnegative `ρ̄_AB` with `tr ρ̄_AB ≤ 1` and `‖ρ̄_AB − ρ_AB‖ ≤ ε` in the (unhalved) trace norm. -/
noncomputable def HminSmooth (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ ρ' : Matrix (a × b) (a × b) ℂ,
    IsSubnormalized ρ' ∧ traceNorm (ρ' - ρ) ≤ ε ∧ h = Hmin ρ'}

/-- `H_0(A) = log₂ |A|`, the logarithm of the alphabet size (dimension) of `A`. -/
noncomputable def H0 (a : Type) [Fintype a] : ℝ := Real.logb 2 (Fintype.card a)

/-- The smooth min-entropy rate `R^ε_min(A|B)_ρ := H^ε_min(A|B)_ρ / H_0(A)` (8). -/
noncomputable def Rmin (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  HminSmooth ε ρ * (((H0 a)⁻¹ : ℝ) : EReal)

/-- The modified min-entropy `h_min(A|B)_ρ = sup_{σ_B ≥ ρ_B} H(A|B)_{ρ/σ}` (p. 40), the supremum
over states (nonnegative, trace one) `σ_B` with `σ_B ≥ ρ_B`. -/
noncomputable def hmin (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ σ : Matrix b b ℂ, IsDensity σ ∧ LoewnerLE (ptraceLeft ρ) σ ∧
    h = condEnt ρ σ}

/-- The smooth modified min-entropy `h^ε_min(A|B)_ρ` (p. 40), over the same `ε`-ball as
`HminSmooth`. -/
noncomputable def hminSmooth (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ ρ' : Matrix (a × b) (a × b) ℂ,
    IsSubnormalized ρ' ∧ traceNorm (ρ' - ρ) ≤ ε ∧ h = hmin ρ'}

end SampMinEnt


