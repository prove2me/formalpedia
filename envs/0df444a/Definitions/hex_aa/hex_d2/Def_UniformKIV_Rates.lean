-- Prove2me | Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
-- name    : UniformKIV_Rates
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:20:50.553346+00:00
-- url     : https://prove2.me/theorems/aad28b7f-3a4e-5090-9110-48176338b018
-- title:
--   Rate quantities and sample-size conditions of Appendices D–H
-- statement:
--   All quantities as printed in the paper, with $l(\eta)=\log(2/\eta)$ and $\kappa=\kappa_x\kappa_z$:
--
--   1. Sample-size thresholds $N_\delta$, $N_{\delta_z}$ and the deviation bounds $\delta_z$ (Lemma E.5), $\delta$ (Lemma E.10), with the auxiliary $\gamma$-terms.
--   2. Assumption D.2 (rate condition, p. 52) and Assumption H.1 (combined rate condition, pp. 93–94).
--   3. Rates $V(n,\mu,\lambda,\eta)$ and $B(n,\mu,\lambda,\eta,h_0)$ of Theorem E.1; $Q_\bullet$, $Q_{res}$ of Theorems G.1/2; $R_\bullet$ and the residuals $R_{res}$ of Theorems H.1 and 3.
--   4. Corollary D.1's constants: Lemma D.6's bound $a$, $\tilde K_\alpha$, and the two values of $\tilde M$.
--   5. Theorem F.1's symbols $\gamma',\gamma''$, $\delta'_z$, $\delta'_\mu,\dots,\delta''''_\mu$, $\Delta_h$, $\Delta_{h_{\mu,\lambda}}$, $C_\eta$ and the bound $C_\eta[A/\lambda+B/(\lambda\sqrt\mu)+C/\sqrt{\lambda\mu}+D/(\sqrt\lambda\,\mu)]$.
--
--   **Formalization Note** $\kappa=\kappa_x\kappa_z$ is used where the paper writes $\kappa$ without defining it; $\delta_z$ takes the '+' form of Lemma E.5.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Appendices D–H, pp. 51–97

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator

open scoped InnerProductSpace
open MeasureTheory

namespace UniformKIV

/-!
# Rate quantities, sample-size thresholds and the explicit bounds of the appendix

Lob, Singh and Vijaykumar, *Uniform inference for kernel instrumental variable regression*,
arXiv:2511.21603v3: `l(η)` (p. 42), Lemma D.5 and Assumption D.2 (`n1`, `n2`, `N_δ`, `N_δz`,
pp. 51–52), Assumption H.1 (pp. 93–94), Lemmas E.3–E.5, E.10 (`γ̃1`, `γ̃2`, `γ̃z`, `δz`, `δ`,
pp. 56–59), Theorem E.1's `V` and `B` (p. 68), `Q•`, `Q_res` (Theorems 2 and G.1, pp. 18, 92),
`R•`, `R_res` (Theorems 3 and H.1, pp. 19, 97), Lemma D.6's `a` and Corollary D.1's `M̃`
(pp. 53–55), Lemma C.5's `K_α` (p. 40), and the symbols of Theorem F.1 (Lemmas F.5–F.9,
pp. 73–77; `C_η` in its proof, p. 87).

**Formalization Note.**
* `kap κx κz = κx κz` is the paper's `κ`, never defined in the text: it is the bound
  `‖S_i‖_HS = ‖ϕ(Z_i)‖ ‖ψ(X_i)‖ ≤ κx κz` behind `‖S_i - S‖_HS ≤ 2κ` (Lemma E.3, p. 57).
* `δz` is Lemma E.5's `2κz l(η){(n_z(µ)/n)^{1/2} + 4κz/(nµ)}` (p. 57), the one paired with `N_δz`.
* `max` is the paper's `∨`; `Real.sqrt`, `Real.log`, real powers `x ^ (y : ℝ)` as printed (all
  arguments are positive on the domains where these are used: `n ≥ 1`, `µ, λ > 0`, `η ∈ (0,1)`).
* `Qdot`, `Rdot` are infima over integers `m ≥ 1` of nonnegative quantities (nonempty, bounded
  below by `0`).
* `KtildeAlpha` is the coefficient `K̃_α` with `K_α = K̃_α ‖T^{-α} h0‖` (Lemma C.5 and the proof
  of Lemma D.2, p. 46): `√C_{2α}` for `α ≤ 1/2`, `κx^{2α-1}` for `α > 1/2`.
* `DeltaH D = ‖h0 - ĥ‖` and `DeltaHml D = ‖h_{µ,λ} - ĥ‖` (Lemma F.9) depend on the sample.
-/

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]

/-- `l(η) = log(2/η)` (p. 42). -/
noncomputable def lfun (η : ℝ) : ℝ := Real.log (2 / η)

/-- The paper's `κ = κx κz`. -/
def kap (κx κz : ℝ) : ℝ := κx * κz

/-- `n1 = 16 κz² n_z(µ)^{-1} µ^{-2}` (Lemma D.5, Assumption D.2). -/
noncomputable def nOne (M : KIVModel 𝒵 𝒳 Hx Hz) (κz μ : ℝ) : ℝ :=
  16 * κz ^ 2 / nz M μ / μ ^ 2

/-- `n2 = 128 l(η)² max{κ²(κz n_z^{1/2}+4)/(λµ), 8κz⁴κx²/(λµ²), 8κ²/(λµ), 32κ²κx²/(λ²µ)}`. -/
noncomputable def nTwo (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz μ lam η : ℝ) : ℝ :=
  128 * lfun η ^ 2 *
    max (max (kap κx κz ^ 2 * (κz * Real.sqrt (nz M μ) + 4) / (lam * μ))
        (8 * κz ^ 4 * κx ^ 2 / (lam * μ ^ 2)))
      (max (8 * kap κx κz ^ 2 / (lam * μ)) (32 * kap κx κz ^ 2 * κx ^ 2 / (lam ^ 2 * μ)))

/-- `N_δ = max{n1, n2}` (Lemma D.5, p. 51). -/
noncomputable def Ndelta (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz μ lam η : ℝ) : ℝ :=
  max (nOne M κz μ) (nTwo M κx κz μ lam η)

/-- `N_δz = 64 κz² l(η) {l(η) n_z(µ) ∨ µ^{-1}}` (Lemma E.5, p. 57). -/
noncomputable def Ndeltaz (M : KIVModel 𝒵 𝒳 Hx Hz) (κz μ η : ℝ) : ℝ :=
  64 * κz ^ 2 * lfun η * max (lfun η * nz M μ) (1 / μ)

/-- Assumption D.2 (p. 52): `n ≥ max{n1, n2, N_δz}`. -/
def AssumptionD2 (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz : ℝ) (n : ℕ) (μ lam η : ℝ) : Prop :=
  0 < μ ∧ 0 < lam ∧
    max (max (nOne M κz μ) (nTwo M κx κz μ lam η)) (Ndeltaz M κz μ η) ≤ (n : ℝ)

/-- Assumption H.1 (pp. 93–94): `n ≥ max{3N_δ, N_δz, µ^{-2} λ^{-1} m̃(λ,µ)^{-1}}`. -/
def AssumptionH1 (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz : ℝ) (n : ℕ) (μ lam η : ℝ) : Prop :=
  0 < μ ∧ 0 < lam ∧
    max (max (3 * Ndelta M κx κz μ lam η) (Ndeltaz M κz μ η))
      (1 / (μ ^ 2 * lam * mtilde M μ lam)) ≤ (n : ℝ)

/-- `γ̃1 = 8 l(η) κ / n^{1/2}` (Lemma E.3). -/
noncomputable def gt1 (κx κz : ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  8 * lfun η * kap κx κz / Real.sqrt n

/-- `γ̃2 = 4 l(η) κz σ̄ / n^{1/2}` (Lemma E.3). -/
noncomputable def gt2 (κz σbar : ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  4 * lfun η * κz * σbar / Real.sqrt n

/-- `γ̃z = 8 l(η) κz² / n^{1/2}` (Lemma E.4). -/
noncomputable def gtz (κz : ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  8 * lfun η * κz ^ 2 / Real.sqrt n

/-- `δz = 2κz l(η){(n_z(µ)/n)^{1/2} + 4κz/(nµ)}` (Lemma E.5). -/
noncomputable def deltaZ (M : KIVModel 𝒵 𝒳 Hx Hz) (κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  2 * κz * lfun η * (Real.sqrt (nz M μ / n) + 4 * κz / (n * μ))

/-- `δ = (κδz γ̃1 + γ̃1²)/(λµ) + γ̃z κx/(2√λ µ) + γ̃1/(2√(λµ)) + γ̃1 κx/(λ√µ)` (Lemma E.10). -/
noncomputable def deltaOp (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz : ℝ) (n : ℕ) (μ lam η : ℝ) : ℝ :=
  (kap κx κz * deltaZ M κz n μ η * gt1 κx κz n η + gt1 κx κz n η ^ 2) / (lam * μ) +
    gtz κz n η * κx / (2 * Real.sqrt lam * μ) +
    gt1 κx κz n η / (2 * Real.sqrt (lam * μ)) +
    gt1 κx κz n η * κx / (lam * Real.sqrt μ)

/-- Theorem E.1's `V(n,µ,λ,η)` (p. 68). -/
noncomputable def Vrate (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam η : ℝ) : ℝ :=
  max (max (max (nz M μ ^ ((3 : ℝ) / 2) * lfun η ^ 4 / ((n : ℝ) ^ 2 * lam ^ 2 * μ))
      (nz M μ ^ ((1 : ℝ) / 2) * lfun η ^ 3 /
        ((n : ℝ) ^ ((3 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2))))
    (max (nz M μ * lfun η ^ 3 / ((n : ℝ) ^ ((3 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2) * μ))
      (lfun η ^ 2 / ((n : ℝ) * lam * μ ^ ((3 : ℝ) / 2)))))
    (nz M μ ^ ((1 : ℝ) / 2) * lfun η ^ 2 / ((n : ℝ) * Real.sqrt (lam * μ)))

/-- Theorem E.1's `B(n,µ,λ,η,h0)` (p. 68; not the bootstrap `B` nor the bias bound `B`). -/
noncomputable def BrateE1 (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam η : ℝ) : ℝ :=
  max (max (lfun η ^ 2 / ((n : ℝ) * lam * μ ^ 2))
      (lfun η ^ 2 * nz M μ / ((n : ℝ) * Real.sqrt (lam * μ))))
    (lfun η ^ 2 * nz M μ ^ ((1 : ℝ) / 2) / ((n : ℝ) * lam * μ)) * biasNorm M μ lam

/-- `Q•(n,λ,µ) = inf_{m ≥ 1} {σ(S_x,m)/λ + m² log(m²)/√(nµλ)}` (Theorems 2, G.1). -/
noncomputable def Qdot (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam : ℝ) : ℝ :=
  ⨅ m : {m : ℕ // 1 ≤ m},
    (localWidth (Sx M) m / lam +
      ((m : ℕ) : ℝ) ^ 2 * Real.log (((m : ℕ) : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * μ * lam))

/-- `Q_res` of Theorems 2 and G.1 with `L = l(η/6) = log(12/η)`:
`({L²/(√n λ µ²)} ∨ {L² n_z(µ)/(√n λ^{1/2} µ^{1/2})}) ‖h_{µ,λ} - h0‖ ∨ n_z(µ) L³/(n λ^{3/2} µ)
∨ L²/(√n λ µ^{3/2})`. -/
noncomputable def Qres (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam η : ℝ) : ℝ :=
  max (max (max (Real.log (12 / η) ^ 2 / (Real.sqrt n * lam * μ ^ 2))
        (Real.log (12 / η) ^ 2 * nz M μ / (Real.sqrt n * Real.sqrt lam * Real.sqrt μ)) *
        ‖hml M μ lam - M.h0‖)
      (nz M μ * Real.log (12 / η) ^ 3 / ((n : ℝ) * lam ^ ((3 : ℝ) / 2) * μ)))
    (Real.log (12 / η) ^ 2 / (Real.sqrt n * lam * μ ^ ((3 : ℝ) / 2)))

/-- `R•(n,λ,µ) = inf_{m ≥ 1}[m^{1/4}{m̃(λ,µ)/(nµλ) + 1/(n²µ²λ²)}^{1/4} + σ(S_x,m)/λ]`
(Theorems 3, H.1). -/
noncomputable def Rdot (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam : ℝ) : ℝ :=
  ⨅ m : {m : ℕ // 1 ≤ m},
    (((m : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
        (mtilde M μ lam / ((n : ℝ) * μ * lam) + 1 / ((n : ℝ) ^ 2 * μ ^ 2 * lam ^ 2)) ^
          ((1 : ℝ) / 4) +
      localWidth (Sx M) m / lam)

/-- Theorem H.1's `R_res = √(2 l(η/7)) [{l(η/14)/(µ²√n λ) + n_z(µ) l(η/14)²/(nλµ^{3/2})}
‖h_{µ,λ} - h0‖ + l(η/14)/(λµ^{3/2}√n) + n_z(µ) l(η/14)³/(n^{3/2}λ²µ²)]` (p. 97). -/
noncomputable def RresH1 (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam η : ℝ) : ℝ :=
  Real.sqrt (2 * lfun (η / 7)) *
    ((lfun (η / 14) / (μ ^ 2 * Real.sqrt n * lam) +
        nz M μ * lfun (η / 14) ^ 2 / ((n : ℝ) * lam * μ ^ ((3 : ℝ) / 2))) *
        ‖hml M μ lam - M.h0‖ +
      lfun (η / 14) / (lam * μ ^ ((3 : ℝ) / 2) * Real.sqrt n) +
      nz M μ * lfun (η / 14) ^ 3 / ((n : ℝ) ^ ((3 : ℝ) / 2) * lam ^ 2 * μ ^ 2))

/-- Theorem 3's `R_res = √(2 log(15/η)) [{log(30/η)/(√n µ² λ) + n_z(µ) log(30/η)²/(nλµ^{3/2})}
‖h_{µ,λ} - h0‖ + log(30/η)/(√n λ µ^{3/2}) + n_z(µ) log(30/η)³/(n^{3/2}λ²µ²)]` (p. 19). -/
noncomputable def Rres3 (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (μ lam η : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (15 / η)) *
    ((Real.log (30 / η) / (Real.sqrt n * μ ^ 2 * lam) +
        nz M μ * Real.log (30 / η) ^ 2 / ((n : ℝ) * lam * μ ^ ((3 : ℝ) / 2))) *
        ‖hml M μ lam - M.h0‖ +
      Real.log (30 / η) / (Real.sqrt n * lam * μ ^ ((3 : ℝ) / 2)) +
      nz M μ * Real.log (30 / η) ^ 3 / ((n : ℝ) ^ ((3 : ℝ) / 2) * lam ^ 2 * μ ^ 2))

/-- Lemma D.6's bound `a = {2κ b_{µ,λ} + 4κ λ^{-1/2} v_{µ,λ} + 2κz² µ^{-1/2} v_{µ,λ} + σ̄ κz}
/ (2√(λµ))` (p. 53). -/
noncomputable def aD6 (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar μ lam : ℝ) : ℝ :=
  (2 * kap κx κz * biasNorm M μ lam + 4 * kap κx κz * lam ^ (-(1 : ℝ) / 2) * projBias M μ lam +
      2 * κz ^ 2 * μ ^ (-(1 : ℝ) / 2) * projBias M μ lam + σbar * κz) /
    (2 * Real.sqrt (lam * μ))

/-- The coefficient `K̃_α` with `K_α = K̃_α ‖T^{-α} h0‖` (Lemma C.5, p. 40). -/
noncomputable def KtildeAlpha (κx α : ℝ) : ℝ :=
  if α ≤ 1 / 2 then Real.sqrt (specConst (2 * α)) else κx ^ (2 * α - 1)

/-- Corollary D.1's `M̃` in the regime `λ = µ^ι` (p. 55), with `K_α ‖T^{-α}h0‖` read as
`K̃_α ‖T^{-α}h0‖` (see Corollary D.1's item): `½{(2κC_α + 4κK̃_α + 2κz²K̃_α)‖w0‖/(1-c_δ) + σ̄κz}`. -/
noncomputable def MtildeIota (κx κz σbar α cδ w0norm : ℝ) : ℝ :=
  (1 / 2) * ((2 * kap κx κz * specConst α + 4 * kap κx κz * KtildeAlpha κx α +
      2 * κz ^ 2 * KtildeAlpha κx α) * w0norm / (1 - cδ) + σbar * κz)

/-- Corollary D.1's `M̃` in the regime `µ = λ/C` (p. 55), same reading:
`½{(2κC_α + 4κK̃_α + 2κz²K̃_α C^{1/2})‖w0‖/(1-c_δ) + σ̄κz}`. -/
noncomputable def MtildeC (κx κz σbar α cδ w0norm C : ℝ) : ℝ :=
  (1 / 2) * ((2 * kap κx κz * specConst α + 4 * kap κx κz * KtildeAlpha κx α +
      2 * κz ^ 2 * KtildeAlpha κx α * Real.sqrt C) * w0norm / (1 - cδ) + σbar * κz)

/-- `γ' = σ̄²κz² + 2l(η){2σ̄²κz²/n + (σ̄⁴κz⁴/n)^{1/2}}` (Lemma F.5). -/
noncomputable def gammaP (κz σbar : ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  σbar ^ 2 * κz ^ 2 + 2 * lfun η * (2 * σbar ^ 2 * κz ^ 2 / n + Real.sqrt (σbar ^ 4 * κz ^ 4 / n))

/-- `γ'' = σ̄² n_z(µ) + 2l(η){2σ̄²κz²/(µ²n) + (σ̄⁴κz⁴/(µ⁴n))^{1/2}}` (Lemma F.6). -/
noncomputable def gammaPP (M : KIVModel 𝒵 𝒳 Hx Hz) (κz σbar : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  σbar ^ 2 * nz M μ +
    2 * lfun η * (2 * σbar ^ 2 * κz ^ 2 / μ ^ 2 / n + Real.sqrt (σbar ^ 4 * κz ^ 4 / μ ^ 4 / n))

/-- `δ'_z = 2l(η){4κz²/(√µ n) + (κz² tr(S_z(S_z+µ)^{-1})/n)^{1/2}}` (Lemma F.7). -/
noncomputable def deltaPz (M : KIVModel 𝒵 𝒳 Hx Hz) (κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  2 * lfun η * (4 * κz ^ 2 / (Real.sqrt μ * n) + Real.sqrt (κz ^ 2 * trz1 M μ / n))

/-- `δ''_z = 2l(η){4κ/(√µ n) + (κx² tr(S_z(S_z+µ)^{-1})/n)^{1/2}}` (Lemma F.7). -/
noncomputable def deltaPPz (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  2 * lfun η * (4 * kap κx κz / (Real.sqrt μ * n) + Real.sqrt (κx ^ 2 * trz1 M μ / n))

/-- `δ'_µ = 2(κz² δz(1+2δz)/µ)² + 4l(η){2κz⁴/(µ²n) + (κz⁶ n_z(µ)/(µ²n))^{1/2}} + 2κz² n_z(µ)`
(Lemma F.8). -/
noncomputable def deltaPmu (M : KIVModel 𝒵 𝒳 Hx Hz) (κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  2 * (κz ^ 2 * deltaZ M κz n μ η * (1 + 2 * deltaZ M κz n μ η) / μ) ^ 2 +
    4 * lfun η * (2 * κz ^ 4 / (μ ^ 2 * n) + Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n))) +
    2 * κz ^ 2 * nz M μ

/-- `δ''_µ = 2(κδz(1+2δz)/µ)² + 4l(η){2κ²/(µ²n) + (κ²κx² n_z(µ)/(µ²n))^{1/2}} + 2κx² n_z(µ)`
(Lemma F.8). -/
noncomputable def deltaPPmu (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  2 * (kap κx κz * deltaZ M κz n μ η * (1 + 2 * deltaZ M κz n μ η) / μ) ^ 2 +
    4 * lfun η * (2 * kap κx κz ^ 2 / (μ ^ 2 * n) +
      Real.sqrt (kap κx κz ^ 2 * κx ^ 2 * nz M μ / (μ ^ 2 * n))) +
    2 * κx ^ 2 * nz M μ

/-- `δ'''_µ = 2l(η){2κ²/(µ²n) + (κ²κx² n_z(µ)/(µ²n))^{1/2}} + κx² n_z(µ)` (Lemma F.8). -/
noncomputable def deltaPPPmu (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  2 * lfun η * (2 * kap κx κz ^ 2 / (μ ^ 2 * n) +
      Real.sqrt (kap κx κz ^ 2 * κx ^ 2 * nz M μ / (μ ^ 2 * n))) +
    κx ^ 2 * nz M μ

/-- `δ''''_µ = κz² tr((S_z+µ)^{-1}S_z) + 2l(η){2κz⁴/(µn) + (κz⁶ tr((S_z+µ)^{-1}S_z)/(µn))^{1/2}}`
(Lemma F.8). -/
noncomputable def deltaPPPPmu (M : KIVModel 𝒵 𝒳 Hx Hz) (κz : ℝ) (n : ℕ) (μ η : ℝ) : ℝ :=
  κz ^ 2 * trz1 M μ +
    2 * lfun η * (2 * κz ^ 4 / (μ * n) + Real.sqrt (κz ^ 6 * trz1 M μ / (μ * n)))

/-- `C_η = 1 + (2 log(1/η))^{1/2}` (proof of Theorem F.1, p. 87). -/
noncomputable def Ceta (η : ℝ) : ℝ := 1 + Real.sqrt (2 * Real.log (1 / η))

/-- `Δ_h = ‖h0 - ĥ‖` (Lemma F.9). -/
noncomputable def DeltaH (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) : ℝ :=
  ‖M.h0 - hHat M n D μ lam‖

/-- `Δ_{h_{µ,λ}} = ‖h_{µ,λ} - ĥ‖` (Lemma F.9). -/
noncomputable def DeltaHml (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) : ℝ :=
  ‖hml M μ lam - hHat M n D μ lam‖

/-- The right-hand side `C_η[A/λ + B/(λ√µ) + C/√(λµ) + D/(√λ µ)]` of Theorem F.1 (p. 87), with
`δ_B = 3δ` and `A, B, C, D` exactly as printed. -/
noncomputable def boundF1 (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (n : ℕ)
    (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam η : ℝ) : ℝ :=
  let κ := kap κx κz
  let δB := 3 * deltaOp M κx κz n μ lam η
  let g1 := gt1 κx κz n η
  let g2 := gt2 κz σbar n η
  let δz := deltaZ M κz n μ η
  let dPz := deltaPz M κz n μ η
  let dPmu := deltaPmu M κz n μ η
  let dPPmu := deltaPPmu M κx κz n μ η
  let dPPPmu := deltaPPPmu M κx κz n μ η
  let dPPPPmu := deltaPPPPmu M κz n μ η
  let gP := gammaP κz σbar n η
  let gPP := gammaPP M κz σbar n μ η
  let b := biasNorm M μ lam
  let v := projBias M μ lam
  let Δh := DeltaH M n D μ lam
  let Δhml := DeltaHml M n D μ lam
  let c60 := Real.sqrt (60 * (1 + 4 * δB ^ 2))
  let A := 2 * δB * Real.sqrt 14 * (g2 * Real.sqrt dPPmu) +
    c60 * (g1 * (b * Real.sqrt dPPPmu + Real.sqrt gPP) + dPz * v * Real.sqrt dPPmu +
      g1 * b * Real.sqrt dPPmu + g2 * Real.sqrt dPPmu)
  let B := 2 * δB * Real.sqrt 14 * (2 * κ * κx * Δh) +
    c60 * (κx * κ * Δhml + μ ^ (-(1 : ℝ) / 2) * g1 * v * Real.sqrt dPPPPmu)
  let C := 2 * δB * Real.sqrt 14 *
      (κ * Δh + (1 / 2) * Real.sqrt gP + (1 / 2) * g2 * Real.sqrt dPmu +
        2 * Δh * Real.sqrt (lam * μ)) +
    c60 * (δz * (κ * b + Real.sqrt gP) + (1 / 2) * κ * Δhml + δz * v * Real.sqrt dPPPPmu +
      (1 / 2) * dPz * v * Real.sqrt dPmu + (1 / 2) * g1 * b * Real.sqrt dPmu +
      (1 / 2) * g2 * Real.sqrt dPmu)
  let Dt := 2 * δB * Real.sqrt 14 * ((1 / 2) * κz ^ 2 * κx * Δh) +
    c60 * ((1 / 2) * κx * κz ^ 2 * Δhml)
  Ceta η * (A / lam + B / (lam * Real.sqrt μ) + C / Real.sqrt (lam * μ) +
    Dt / (Real.sqrt lam * μ))

end UniformKIV


