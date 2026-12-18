-- Prove2me | Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions
-- name    : RiskBasedADL_TailFunctions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:26.41748+00:00
-- url     : https://prove2.me/theorems/48267904-8a6a-5510-b609-5165c857b354
-- title:
--   Auxiliary functions of Appendix A: $v(\ell)$, $p^{(z)}_i$, $\bar p_i$, $h_\beta$, $\ell_\beta$, $v_\beta$, stressed set, KKT systems
-- statement:
--   - $v(\ell)=\mathbb E[(p_T-p_\tau)\mathbf 1\{p_T-p_\tau\ge p_\tau\ell^{-1}\}]$ for $\ell>0$, and $v(0)=0$ (eq. (41), p. 39).
--   - Bankruptcy price $p^{(z)}_i(x_i)=(q_ip^{(e)}_i+m_i-x_ip_\tau)/(q_i-x_i)$ for $x_i<q_i$, and $p^{(z)}_i(q_i)=+\infty$ (Lemma A.13).
--   - $p_\beta=\mathrm{VaR}_\beta(p_T)$, $\bar p_i(x_i)=\max\{p_\beta,p^{(z)}_i(x_i)\}$ and $h_\beta(x_i)=\mathbb E[(p_T-p_\tau)\mathbf 1\{p_T\ge\bar p_i(x_i)\}]$ (Lemma A.14).
--   - $\ell_\beta=p_\tau/(p_\beta-p_\tau)$ if $p_\beta>p_\tau$, and $+\infty$ otherwise. $v_\beta(\ell)=\mathbb E[(p_T-p_\tau)\mathbf 1\{p_T-p_\tau>p_\tau\max\{\ell_\beta^{-1},\ell^{-1}\}\}]$, with $(+\infty)^{-1}=0$ and $0^{-1}=+\infty$ (p. 56).
--   - The stressed condition $\ell_i(x_i)\ge\ell_\beta$ (Proposition A.18).
--   - The optimality systems of Lemma A.14 (in $h_\beta$) and Corollary A.16 (in $v_\beta$).
--   - The perturbation $x^\star(\varepsilon)$ of Proposition A.18.
--
--   **Formalization Note** The infinite bankruptcy price is the top element of `EReal`, so the event $\{p_T\ge\bar p_i(q_i)\}$ is empty and $h_\beta(q_i)=0$. The values $v(0)=0$ and $v_\beta(0)=0$ come from explicit case splits.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, eq. (41), p. 39; Lemma A.13–A.14, pp. 51–52; p. 56; Proposition A.18, p. 57

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR

open MeasureTheory

namespace RiskBasedADL

/-- The price quantile `p_β = VaR_β(p_T)` (arXiv:2603.15963v2, Section 2.5, p. 16). -/
noncomputable def pBeta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (β : ℝ) : ℝ :=
  VaR P pT β

namespace SingleAssetModel

variable {n : ℕ} (M : SingleAssetModel n)

/-- **Marginal expected shortfall exposure** `v(ℓ)` (arXiv:2603.15963v2, eq. (41), p. 39):
`v(ℓ) = E[(p_T − pτ) 1{p_T − pτ ≥ pτ ℓ⁻¹}]` for `ℓ > 0`, and `v(0) = 0`.

**Formalization Note** The case `ℓ = 0` is the paper's `v(0) = 0` (threshold `+∞`); the paper
uses `v` on `[0, ∞)` only. -/
noncomputable def vFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (ℓ : ℝ) : ℝ :=
  if ℓ = 0 then 0 else
    ∫ ω, Set.indicator {ω | M.pτ / ℓ ≤ pT ω - M.pτ} (fun ω => pT ω - M.pτ) ω ∂P

/-- The bankruptcy price formula `(qᵢ p^(e)_i + mᵢ − xᵢ pτ)/(qᵢ − xᵢ)` for `xᵢ < qᵢ`
(Lemma A.13, p. 51). -/
noncomputable def pzR (i : Fin n) (x : ℝ) : ℝ :=
  (M.q i * M.pe i + M.m i - x * M.pτ) / (M.q i - x)

/-- **Bankruptcy (zero-equity) price** `p^(z)_i(xᵢ)` (Lemma A.13, p. 51; eq. (38), p. 39), with the
convention `p^(z)_i(qᵢ) = +∞` (here: `⊤` for every `xᵢ ≥ qᵢ`; only `xᵢ ∈ [0, qᵢ]` is used). -/
noncomputable def pz (i : Fin n) (x : ℝ) : EReal :=
  if x < M.q i then ((M.pzR i x : ℝ) : EReal) else ⊤

/-- `p̄ᵢ(xᵢ) = max{p_β, p^(z)_i(xᵢ)}` (Lemma A.14, p. 52), in `EReal` because
`p^(z)_i(qᵢ) = +∞`. -/
noncomputable def pbar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (i : Fin n) (x : ℝ) : EReal :=
  max ((pBeta P pT β : ℝ) : EReal) (M.pz i x)

/-- `h_β(xᵢ) = E[(p_T − pτ) 1{p_T ≥ p̄ᵢ(xᵢ)}]` (Lemma A.14, p. 52); it depends on `i` through
`p^(z)_i`. At `xᵢ = qᵢ` the event is empty (`p̄ᵢ(qᵢ) = +∞`), so `h_β(qᵢ) = 0`. -/
noncomputable def hBeta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (i : Fin n) (x : ℝ) : ℝ :=
  ∫ ω, Set.indicator {ω | M.pbar P pT β i x ≤ ((pT ω : ℝ) : EReal)} (fun ω => pT ω - M.pτ) ω ∂P

/-- `ℓ_β⁻¹` (Section 2.5, p. 16, and p. 56): `ℓ_β = pτ/(p_β − pτ)` if `p_β > pτ` and `ℓ_β = +∞`
otherwise, so `ℓ_β⁻¹ = (p_β − pτ)/pτ` if `p_β > pτ` and `ℓ_β⁻¹ = (+∞)⁻¹ = 0` otherwise. -/
noncomputable def levBetaInv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (β : ℝ) : ℝ :=
  if M.pτ < pBeta P pT β then (pBeta P pT β - M.pτ) / M.pτ else 0

/-- `v_β(ℓ) = E[(p_T − pτ) 1{p_T − pτ > pτ max{ℓ_β⁻¹, ℓ⁻¹}}]` (p. 56) with the conventions
`(+∞)⁻¹ = 0` (in `levBetaInv`) and `0⁻¹ = +∞` (so `v_β(0) = 0`: the event is empty). -/
noncomputable def vBeta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (ℓ : ℝ) : ℝ :=
  if ℓ = 0 then 0 else
    ∫ ω, Set.indicator {ω | M.pτ * max (M.levBetaInv P pT β) ℓ⁻¹ < pT ω - M.pτ}
      (fun ω => pT ω - M.pτ) ω ∂P

/-- Account `i` with allocation `xᵢ` is **stressed**, `ℓᵢ(xᵢ) ≥ ℓ_β` (Proposition A.18, p. 57),
with `ℓ_β = pτ/(p_β − pτ)` if `p_β > pτ` and `ℓ_β = +∞` (never reached) otherwise. -/
def InStressed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (i : Fin n) (x : ℝ) : Prop :=
  M.pτ < pBeta P pT β ∧ M.pτ / (pBeta P pT β - M.pτ) ≤ M.lev i x

/-- The **CVaR optimality system in `h_β`** of Lemma A.14 (p. 52) for an allocation `x` and a
multiplier `θ`: for each `i`, `0 < xᵢ < qᵢ ⟹ h_β(xᵢ) = θ`, `xᵢ = 0 ⟹ h_β(0) ≤ θ`,
`xᵢ = qᵢ ⟹ h_β(qᵢ) ≥ θ`. -/
def CVaRKKT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (x : Fin n → ℝ) (θ : ℝ) : Prop :=
  ∀ i, (0 < x i ∧ x i < M.q i → M.hBeta P pT β i (x i) = θ) ∧
    (x i = 0 → M.hBeta P pT β i 0 ≤ θ) ∧
    (x i = M.q i → θ ≤ M.hBeta P pT β i (M.q i))

/-- The **CVaR optimality system in leverage** of Corollary A.16 (p. 56): for each `i`,
`0 < xᵢ < qᵢ ⟹ v_β(ℓᵢ(xᵢ)) = θ`, `xᵢ = 0 ⟹ v_β(ℓᵢ(0)) ≤ θ`, `xᵢ = qᵢ ⟹ v_β(ℓᵢ(qᵢ)) ≥ θ`. -/
def CVaRKKTLev {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ) (β : ℝ)
    (x : Fin n → ℝ) (θ : ℝ) : Prop :=
  ∀ i, (0 < x i ∧ x i < M.q i → M.vBeta P pT β (M.lev i (x i)) = θ) ∧
    (x i = 0 → M.vBeta P pT β (M.lev i 0) ≤ θ) ∧
    (x i = M.q i → θ ≤ M.vBeta P pT β (M.lev i (M.q i)))

/-- The perturbed allocation `x⋆(ε)` of Proposition A.18 (p. 57): `x⋆_i(ε) = x⋆_i + ε`,
`x⋆_j(ε) = x⋆_j − ε`, `x⋆_k(ε) = x⋆_k` for `k ∉ {i, j}` (used with `i ≠ j`). -/
def perturb (x : Fin n → ℝ) (i j : Fin n) (ε : ℝ) : Fin n → ℝ :=
  Function.update (Function.update x i (x i + ε)) j (x j - ε)

end SingleAssetModel

end RiskBasedADL


