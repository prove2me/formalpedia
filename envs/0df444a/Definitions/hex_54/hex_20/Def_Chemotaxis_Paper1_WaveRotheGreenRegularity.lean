-- Prove2me | Definitions.hex_54.hex_20.Def_Chemotaxis_Paper1_WaveRotheGreenRegularity
-- name    : Chemotaxis_Paper1_WaveRotheGreenRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:26.035028+00:00
-- url     : https://prove2.me/theorems/5420e974-e902-5deb-9359-2668e0aa4cc4
-- title:
--   Continuity of Exponential Tails and Green Convolution Regularity
-- statement:
--   Let $H\colon\mathbb R\to\mathbb R$ be continuous. The upper and lower exponential tails are
--   $$
--   T_r^+(x)=\int_{(x,\infty)}e^{-ry}H(y)\,dy,\qquad T_r^-(x)=\int_{(-\infty,x]}e^{-ry}H(y)\,dy.
--   $$
--   For any $r\in\mathbb R$, each tail is continuous on $\mathbb R$ provided $e^{-ry}H(y)$ is integrable on the corresponding half-line for every real cutoff. For the Green convolution with characteristic roots $r_+$ and $r_-$, suppose that for every $t\in\mathbb R$, the weighted source $e^{-r_+y}H(y)$ is integrable on $(t,\infty)$ and $e^{-r_-y}H(y)$ is integrable on $(-\infty,t]$. Then the second derivative of the convolution is continuous, its first derivative is $C^1$, and the convolution is $C^2$ on $\mathbb R$.
--
--   These auxiliary regularity facts specify the separate tail conditions under which a continuous source yields a twice continuously differentiable Green convolution.
-- source:
--   Chemotaxis/Paper1/WaveRotheGreenRegularity.lean, lines 35-95, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_8c.Def_Chemotaxis_Paper1_WaveGreenIdentity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- The tails `tailHi`/`tailLo` are continuous (they are differentiable by the
committed FTC lemmas). -/
theorem tailHi_continuous {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight r H) (Ioi t)) :
    Continuous (tailHi r H) :=
  continuous_iff_continuousAt.2 fun x =>
    (tailHi_hasDerivAt hH hHi x).continuousAt
theorem tailLo_continuous {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight r H) (Iic t)) :
    Continuous (tailLo r H) :=
  continuous_iff_continuousAt.2 fun x =>
    (tailLo_hasDerivAt hH hLo x).continuousAt
/-- **Continuity of the second derivative `greenConvDeriv2 c lam H`.**
Built directly from continuity of `exp`, the tails, and the source `H`. -/
theorem greenConv_continuous_deriv2 {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    Continuous (greenConvDeriv2 c lam H) := by
  unfold greenConvDeriv2
  have hexpP : Continuous (fun x : ℝ => Real.exp (greenRootPlus c lam * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexpM : Continuous (fun x : ℝ => Real.exp (greenRootMinus c lam * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hTH : Continuous (tailHi (greenRootPlus c lam) H) := tailHi_continuous hH hHi
  have hTL : Continuous (tailLo (greenRootMinus c lam) H) := tailLo_continuous hH hLo
  fun_prop (disch := assumption)
/-- **The first derivative `greenConvDeriv c lam H` is `C¹` (continuously
differentiable):** it is differentiable everywhere (with derivative
`greenConvDeriv2`) and that derivative is continuous. -/
theorem greenConvDeriv_contDiff_one {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 1 (greenConvDeriv c lam H) := by
  have hdiff : Differentiable ℝ (greenConvDeriv c lam H) :=
    fun x => (greenConvDeriv_hasDerivAt hH hHi hLo x).differentiableAt
  have hderiv : deriv (greenConvDeriv c lam H) = greenConvDeriv2 c lam H := by
    funext x; exact (greenConvDeriv_hasDerivAt hH hHi hLo x).deriv
  have hcont : Continuous (deriv (greenConvDeriv c lam H)) := by
    rw [hderiv]; exact greenConv_continuous_deriv2 hH hHi hLo
  exact contDiff_one_iff_deriv.2 ⟨hdiff, hcont⟩
/-- **`greenConv c lam H` is `C²`.**
`W = greenConv` is differentiable with derivative `greenConvDeriv`, and
`greenConvDeriv` is `C¹` (previous lemma), so `W` is `C²`. -/
theorem greenConv_contDiff_two {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 2 (greenConv c lam H) := by
  have hdiff : Differentiable ℝ (greenConv c lam H) :=
    fun x => (greenConv_hasDerivAt hH hHi hLo x).differentiableAt
  have hderiv : deriv (greenConv c lam H) = greenConvDeriv c lam H := by
    funext x; exact (greenConv_hasDerivAt hH hHi hLo x).deriv
  have hone : ContDiff ℝ 1 (deriv (greenConv c lam H)) := by
    rw [hderiv]; exact greenConvDeriv_contDiff_one hH hHi hLo
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff, ?_, hone⟩
  intro hω
  exact absurd hω (by decide)
end Chemotaxis.Paper1
end
end


