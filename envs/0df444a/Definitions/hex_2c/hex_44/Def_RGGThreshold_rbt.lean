-- Prove2me | Definitions.hex_2c.hex_44.Def_RGGThreshold_rbt
-- name    : RGGThreshold_rbt
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:36.95167+00:00
-- url     : https://prove2.me/theorems/2c44a29e-cb0e-5744-9391-79a87a1d6415
-- title:
--   Quadratic-form objects for Lemma 7.4 (Section 8)
-- statement:
--   Objects used in the spectral-free proof of Lemma 7.4 of Hunter–Milojević–Sudakov.
--
--   1. The truncation level $b=10\sqrt{\log d/d}$.
--   2. The symmetric zero-diagonal matrix $M$ with $M_{ij}=M_{ji}=\tfrac{\sqrt d}{2}(\lambda_{sij}+q_{sij})$ for $v<i<j$ and $M_{ij}=0$ otherwise, so that $\sum_{v<i<j}(\lambda_{sij}+q_{sij})\sqrt d\,u_iu_j=u^{\mathsf T}Mu$.
--   3. The weights $\kappa_{ij}=\lambda(\alpha_{sij})(\lambda(\alpha_{sij})+\alpha_{sij})\,d/2$ for $v<i<j$ (zero otherwise), so that $Y^\prime=\sum_{i,j}\kappa_{ij}u_i^2u_j^2$.
--   4. For a matrix $M$, means $m$, second moments $e$ and fourth moments $f$ of independent coordinates: $\mathbb E[u^{\mathsf T}Mu]=\sum_{i,j}M_{ij}m_im_j$, half the variance $2\sum_i\sigma_i^2(\sum_jM_{ij}m_j)^2+\sum_{i,j}M_{ij}^2\sigma_i^2\sigma_j^2$ ($\sigma_i^2=e_i-m_i^2$), $\delta_2=b^4\sum_{i,j}M_{ij}^2+b^2\sum_i(\sum_jM_{ij}m_j)^2$, the mean $\sum_{i,j}\kappa_{ij}e_ie_j$ of $\sum\kappa_{ij}u_i^2u_j^2$, and the variance bound $\sum_if_i(\sum_j(\kappa_{ij}+\kappa_{ji})e_j)^2+\sum_{i,j}(\kappa_{ij}+\kappa_{ji})^2f_if_j$.
-- source:
--   Hunter–Milojević–Sudakov, arXiv:2607.22480 (STOC 2027 #822), Section 8, pp.26–33 (definitions of X, Y, M, Proposition 8.3)

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

namespace RGGThreshold

/-- The truncation level `b = 10 √(log d / d)` of the revealed coordinates. -/
noncomputable def rbtB (d : ℕ) : ℝ := 10 * Real.sqrt (Real.log d / d)

/-- The symmetric zero-diagonal matrix `M` with `X = uᵀ M u` (Section 8):
`M_ij = M_ji = (√d/2)(λ_{sij} + q_{sij})` for `v < i < j`, and `0` on the diagonal and on indices `≤ v`. -/
noncomputable def rbtM {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if v < i ∧ i < j then Real.sqrt d / 2 * (lamS p d H v.val W i j + qS p d H v i j)
  else if v < j ∧ j < i then Real.sqrt d / 2 * (lamS p d H v.val W j i + qS p d H v j i)
  else 0

/-- The weights `κ_ij = λ(α_{sij})(λ(α_{sij}) + α_{sij}) d / 2` for `v < i < j` (`0` otherwise), so that
`Y' = ∑_{i,j} κ_ij u_i² u_j²`. -/
noncomputable def rbtKap {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if v < i ∧ i < j then
    millsLam (alphaS p d H v.val W i j) * (millsLam (alphaS p d H v.val W i j) +
      alphaS p d H v.val W i j) * d / 2
  else 0

/-- `E[uᵀMu] = ∑_{i,j} M_ij m_i m_j` for independent coordinates with means `m` (zero diagonal). -/
noncomputable def qfMean {n : ℕ} (M : Fin n → Fin n → ℝ) (m : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * m i * m j

/-- Half the variance of `uᵀMu` for independent coordinates with means `m` and second moments `e`:
`2 ∑_i σ_i² (∑_j M_ij m_j)² + ∑_{i,j} M_ij² σ_i² σ_j²`, `σ_i² = e_i - m_i²`. -/
noncomputable def qfHalfVar {n : ℕ} (M : Fin n → Fin n → ℝ) (m e : Fin n → ℝ) : ℝ :=
  2 * ∑ i, (e i - m i ^ 2) * (∑ j, M i j * m j) ^ 2 +
    ∑ i, ∑ j, M i j ^ 2 * (e i - m i ^ 2) * (e j - m j ^ 2)

/-- `δ₂ = b⁴ ‖M‖_F² + b² ‖M m‖₂²` (Proposition 8.3 with `σ = b`). -/
noncomputable def qfDelta2 {n : ℕ} (M : Fin n → Fin n → ℝ) (m : Fin n → ℝ) (b : ℝ) : ℝ :=
  b ^ 4 * ∑ i, ∑ j, M i j ^ 2 + b ^ 2 * ∑ i, (∑ j, M i j * m j) ^ 2

/-- `E[∑_{i,j} κ_ij u_i² u_j²] = ∑_{i,j} κ_ij e_i e_j` (zero diagonal). -/
noncomputable def qfMeanY {n : ℕ} (κ : Fin n → Fin n → ℝ) (e : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, κ i j * e i * e j

/-- Variance bound for `∑_{i,j} κ_ij u_i² u_j²` in terms of second moments `e` and fourth moments `f`. -/
noncomputable def qfVarY {n : ℕ} (κ : Fin n → Fin n → ℝ) (e f : Fin n → ℝ) : ℝ :=
  ∑ i, f i * (∑ j, (κ i j + κ j i) * e j) ^ 2 + ∑ i, ∑ j, (κ i j + κ j i) ^ 2 * f i * f j

end RGGThreshold


