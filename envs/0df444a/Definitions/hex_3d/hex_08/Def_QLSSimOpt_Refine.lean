-- Prove2me | Definitions.hex_3d.hex_08.Def_QLSSimOpt_Refine
-- name    : QLSSimOpt_Refine
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:12.916666+00:00
-- url     : https://prove2.me/theorems/3d082fea-a77b-5c56-b26a-c82ecc062b3f
-- title:
--   Polynomials of the matrix-only refinement: δ, ℓ and R_{δ,η} of (33), Lemma 2.5 properties, c_{κ,η} of (37) (pp. 8, 21–22)
-- statement:
--   * Lemma 5.2 (p. 22): $\delta=\min\{1/(\kappa\alpha_H),1/\sqrt{12}\}$ (`filterDelta`).
--   * (33): $\ell=\lceil\log(2/\eta)/(\sqrt2\,\delta)\rceil$ (natural log, `filterDeg`) and $R_{\delta,\eta}(x)=T_\ell\!\big(-1+2\frac{x^2-\delta^2}{1-\delta^2}\big)/T_\ell\!\big(-\frac{1+\delta^2}{1-\delta^2}\big)$ (`filterPoly`, via the published `chebFilterPoly`).
--   * `matPoly p M` is $p(M)$ for a real polynomial and a complex square matrix.
--   * `IsNegPowApprox δ ε p` is the content of Lemma 2.5 (p. 8) other than the degree: $p$ real and even, $|p(x)|\le1$ for $|x|\le1$, $|p(x)-\delta^2/(2x^2)|\le\varepsilon$ for $\delta\le|x|\le1$.
--   * (37): $c_{\kappa,\eta}=(1+2p)/4$ for a given $p=p_{1/\kappa,\eta}$ (`corrPoly`).
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 2.5, (33), Lemma 5.2 and (37), p. 8, 21-22

import Mathlib
import Definitions.hex_eb.hex_33.Def_QAlgorithms_Defs_SpectralFilter
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

/-!
# Polynomials of the matrix-only refinement

Gao, Ji and Liu, arXiv:2609.33686v1, §2.4 (Lemma 2.5's properties, p. 8), §5.1 ((33), p. 21;
Lemma 5.2, p. 22) and §5.2 ((37), p. 22).

The kernel filter `R_{δ,η}` of (33) is the published `QAlgorithms.chebFilterPoly ℓ δ`
`= T_ℓ(−1 + 2(x² − δ²)/(1 − δ²)) / T_ℓ(−1 + 2(−δ²)/(1 − δ²))`; its denominator equals the paper's
`T_ℓ(−(1 + δ²)/(1 − δ²))`. Polynomials are applied to matrices by `Polynomial.aeval` (`p(M)`).
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix

/-- Lemma 5.2 (p. 22): `δ = min{1/(κ α_H), 1/√12}`. -/
noncomputable def filterDelta (κ : ℝ) : ℝ := min (1 / (κ * alphaH κ)) (1 / Real.sqrt 12)

/-- (33): `ℓ = ⌈log(2/η) / (√2 δ)⌉` (natural logarithm). -/
noncomputable def filterDeg (δ η : ℝ) : ℕ := ⌈Real.log (2 / η) / (Real.sqrt 2 * δ)⌉₊

/-- (33): `R_{δ,η}(x) = T_ℓ(−1 + 2(x² − δ²)/(1 − δ²)) / T_ℓ(−(1 + δ²)/(1 − δ²))`. -/
noncomputable def filterPoly (δ η : ℝ) : Polynomial ℝ := chebFilterPoly (filterDeg δ η) δ

/-- `p(M)` for a real polynomial `p` and a complex square matrix `M`. -/
noncomputable def matPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Polynomial ℝ)
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Polynomial.aeval M p

/-- Lemma 2.5 (p. 8), properties of `p_{δ,ε}` other than the degree: `p` is a real even polynomial,
`|p(x)| ≤ 1` for `|x| ≤ 1` and `|p(x) − δ²/(2x²)| ≤ ε` for `δ ≤ |x| ≤ 1`. -/
def IsNegPowApprox (δ ε : ℝ) (p : Polynomial ℝ) : Prop :=
  (∀ x : ℝ, p.eval (-x) = p.eval x) ∧ (∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ 1) ∧
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 → |p.eval x - δ ^ 2 / (2 * x ^ 2)| ≤ ε

/-- (37): `c_{κ,η} = (1 + 2 p_{1/κ,η}) / 4`, for a given polynomial `p = p_{1/κ,η}`. -/
noncomputable def corrPoly (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 4) + Polynomial.C (1 / 2) * p

end QLSSimOpt


