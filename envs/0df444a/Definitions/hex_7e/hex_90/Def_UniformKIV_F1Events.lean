-- Prove2me | Definitions.hex_7e.hex_90.Def_UniformKIV_F1Events
-- name    : UniformKIV_F1Events
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:33:07.699048+00:00
-- url     : https://prove2.me/theorems/7e90bdc1-ba06-562d-89a1-4e9078624bda
-- title:
--   The ten sample events behind the feasible bootstrap bound (Theorem F.1)
-- statement:
--   Let $(Z_i,X_i,Y_i)_{i\le n}$ be a sample from the KIV model, with features $\phi(Z_i)\in H_z$, $\psi(X_i)\in H_x$ and true residuals $\varepsilon_i=Y_i-h_0(X_i)$. Write $S_{z,i}=\phi(Z_i)\otimes\phi(Z_i)^*$, $S_i=\phi(Z_i)\otimes\psi(X_i)^*$, $\hat S_z=\mathbb E_n S_{z,i}$, $\hat S=\mathbb E_n S_i$ and $R_\mu=(S_z+\mu)^{-1}$. The predicate `F1Good` says that the sample lies in the intersection of the following ten events, each of which the paper shows to have probability at least $1-\eta$:
--
--   1. $\|\hat S-S\|_{op}\le\tilde\gamma_1$ and 2. $\|\mathbb E_n[\phi(Z_i)\varepsilon_i]\|\le\tilde\gamma_2$ (Lemma E.3);
--   3. $\|\hat S_z-S_z\|_{op}\le\tilde\gamma_z$ (Lemma E.4);
--   4. $\|R_\mu(\hat S_z-S_z)\|_{op}\le\delta_z$ (Lemma E.5);
--   5. $\|(\hat S_z-S_z)R_\mu u\|\le\delta'_z\langle u,R_\mu u\rangle^{1/2}$ for all $u\in H_z$ (Lemma F.7);
--   6. $\mathbb E_n\|\phi(Z_i)\varepsilon_i\|^2\le\gamma'$ (Lemma F.5);
--   7. $\mathbb E_n\|R_\mu\phi(Z_i)\varepsilon_i\|^2\le\gamma''$ (Lemma F.6);
--   8. $\mathbb E_n\|S_{z,i}R_\mu\|_{op}^2\le\kappa_z^2 n_z(\mu)+2l(\eta)\big(\tfrac{2\kappa_z^4}{\mu^2 n}+\sqrt{\kappa_z^6 n_z(\mu)/(\mu^2 n)}\big)$ (Lemma F.8 (i), Bernstein step);
--   9. $\mathbb E_n\|S_i^*R_\mu\|_{op}^2\le\delta'''_\mu$ (Lemma F.8 (ii));
--   10. $\mathbb E_n\|R_\mu^{1/2}S_{z,i}\|_{op}^2\le\delta''''_\mu$ (Lemma F.8 (iii)).
--
--   The rate symbols $\tilde\gamma_1,\tilde\gamma_2,\tilde\gamma_z,\delta_z,\delta'_z,\gamma',\gamma'',\delta'''_\mu,\delta''''_\mu$ are those of the definition file `UniformKIV_Rates`. On this event, the deterministic arguments of Lemmas F.10–F.12 bound the feasible bootstrap error conditionally on the data. The predicate is the bookkeeping device that separates the sample randomness from the multiplier randomness in Theorem F.1.
--
--   The file also defines `EnPhiEps`, the empirical mean $\mathbb E_n[\phi(Z_i)\varepsilon_i]$ with the true residual.
--
--   **Formalization Note.** The operator norms of rank-one operators are written out: $\|S_{z,i}R_\mu\|=\|\phi(Z_i)\|\,\|R_\mu\phi(Z_i)\|$, $\|S_i^*R_\mu\|=\|\psi(X_i)\|\,\|R_\mu\phi(Z_i)\|$ and $\|R_\mu^{1/2}S_{z,i}\|^2=\|\phi(Z_i)\|^2\langle\phi(Z_i),R_\mu\phi(Z_i)\rangle$. The Hilbert–Schmidt bound of Lemma F.7 on $(\hat S_z-S_z)R_\mu^{1/2}$ enters only through event 5, which it implies.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Lemmas E.3, E.4, E.5 (pp. 56–57), Lemmas F.5–F.8 (pp. 73–76), and the proof of Theorem F.1 (pp. 87–88).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory

namespace UniformKIV

/-!
# The high-probability data events behind Theorem F.1

Lob, Singh and Vijaykumar, *Uniform inference for kernel instrumental variable regression*,
arXiv:2511.21603v3: the events of Lemmas E.3, E.4, E.5 (pp. 56–57) and F.5–F.8 (pp. 73–76) that
are collected in the proof of Theorem F.1 (pp. 87–88).

**Formalization Note.** `F1Good` is the conjunction of the ten sample events, written with the
rate symbols of `Def_UniformKIV_Rates`. Rank-one operator norms are written out:
`‖S_{z,i}(S_z+µ)^{-1}‖ = ‖ϕ(Z_i)‖ ‖(S_z+µ)^{-1}ϕ(Z_i)‖`, `‖S_i^*(S_z+µ)^{-1}‖ =
‖ψ(X_i)‖ ‖(S_z+µ)^{-1}ϕ(Z_i)‖`, `‖(S_z+µ)^{-1/2}S_{z,i}‖² = ‖ϕ(Z_i)‖² ⟪ϕ(Z_i),(S_z+µ)^{-1}ϕ(Z_i)⟫`,
and the Hilbert–Schmidt bound of Lemma F.7 on `(Ŝ_z - S_z)(S_z+µ)^{-1/2}` is used through its
consequence `‖(Ŝ_z - S_z)(S_z+µ)^{-1}u‖ ≤ δ'_z ⟪u,(S_z+µ)^{-1}u⟫^{1/2}`. The noise is the true
residual `ε_i = Y_i - h0(X_i)` (`resid`).
-/

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]

/-- `E_n[ϕ(Z) ε] = (1/n) Σ_i ε_i ϕ(Z_i)` with the true residual `ε_i = Y_i - h0(X_i)`. -/
noncomputable def EnPhiEps (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) : Hz :=
  (n : ℝ)⁻¹ • ∑ i, resid M (D i) • M.ϕ (D i).1

/-- The ten sample events of Lemmas E.3–E.5 and F.5–F.8 used in Theorem F.1. -/
def F1Good (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ η : ℝ) : Prop :=
  -- Lemma E.3: `‖Ŝ - S‖ ≤ γ̃1`, `‖E_n[ϕ(Z)ε]‖ ≤ γ̃2`
  ‖SHat M n D - S M‖ ≤ gt1 κx κz n η ∧
  ‖EnPhiEps M n D‖ ≤ gt2 κz σbar n η ∧
  -- Lemma E.4: `‖Ŝ_z - S_z‖ ≤ γ̃z`
  ‖SzHat M n D - Sz M‖ ≤ gtz κz n η ∧
  -- Lemma E.5: `‖(S_z+µ)^{-1}(Ŝ_z - S_z)‖ ≤ δz`
  ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ deltaZ M κz n μ η ∧
  -- Lemma F.7: `‖(Ŝ_z - S_z)(S_z+µ)^{-1/2}‖ ≤ δ'_z`
  (∀ u : Hz, ‖(SzHat M n D - Sz M) (Rz M μ u)‖ ≤
    deltaPz M κz n μ η * Real.sqrt ⟪u, Rz M μ u⟫_ℝ) ∧
  -- Lemma F.5: `E_n‖ϕ(Z_i)ε_i‖² ≤ γ'`
  (n : ℝ)⁻¹ * ∑ i, ‖resid M (D i) • M.ϕ (D i).1‖ ^ 2 ≤ gammaP κz σbar n η ∧
  -- Lemma F.6: `E_n‖(S_z+µ)^{-1}ϕ(Z_i)ε_i‖² ≤ γ''`
  (n : ℝ)⁻¹ * ∑ i, ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖ ^ 2 ≤ gammaPP M κz σbar n μ η ∧
  -- Lemma F.8 (i), Bernstein part: `E_n‖S_{z,i}(S_z+µ)^{-1}‖²`
  (n : ℝ)⁻¹ * ∑ i, ‖M.ϕ (D i).1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤
    κz ^ 2 * nz M μ + 2 * lfun η * (2 * κz ^ 4 / (μ ^ 2 * n) +
      Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n))) ∧
  -- Lemma F.8 (ii): `E_n‖S_i^*(S_z+µ)^{-1}‖² ≤ δ'''_µ`
  (n : ℝ)⁻¹ * ∑ i, ‖M.ψ (D i).2.1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤
    deltaPPPmu M κx κz n μ η ∧
  -- Lemma F.8 (iii): `E_n‖(S_z+µ)^{-1/2}S_{z,i}‖² ≤ δ''''_µ`
  (n : ℝ)⁻¹ * ∑ i, ‖M.ϕ (D i).1‖ ^ 2 * ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ ≤
    deltaPPPPmu M κz n μ η

end UniformKIV


