-- Prove2me | Definitions.hex_cc.hex_9f.Def_Chemotaxis_Paper3_IntervalDomainFluxRemainderDerivative
-- name    : Chemotaxis_Paper3_IntervalDomainFluxRemainderDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:33.015311+00:00
-- url     : https://prove2.me/theorems/cc9fddb4-6a37-59cd-acb7-7daa64d8d55d
-- title:
--   Spatial derivative of the eliminated flux remainder for unit motility exponent
-- statement:
--   For $m=1$, let $w=u-u_*$ and let $q_*$ be the constant equilibrium sensitivity factor. The three-term remainder profile is $R=wq_*z_{1,x}+(u_*+w)q_*z_{2,x}+(u_*+w)(q-q_*)z_x$. At any point where $w$, $z_{1,x}$, $z_{2,x}$, $q$, and $z_x$ are differentiable, its derivative is
--
--   $$
--   \begin{aligned}
--   R_x={}&w_xq_*z_{1,x}+wq_*z_{1,xx}+w_xq_*z_{2,x}+(u_*+w)q_*z_{2,xx}\\
--   &+w_x(q-q_*)z_x+(u_*+w)q_xz_x+(u_*+w)(q-q_*)z_{xx}.
--   \end{aligned}
--   $$
--
--   The accompanying bounds include $0\le L\le M\le1$ and $U\ge0$. With the prescribed coefficient bounds, the auxiliary constant $|q_*|(C_1+C_2)+C_qC_z+UC_{q_x}C_z$ is nonnegative, where the constants correspond to $z_{1,x}$, $z_{2,x}$, $q-q_*$, $z_x$, and $q_x$. The derivative identity and these bounds separate the lower-order factors from the three second-derivative factors, which are retained in $L^2$ rather than bounded pointwise.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxRemainderDerivative.lean, lines 10-96, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Real
noncomputable section
/-- Derivative of the three-term eliminated flux remainder when `m = 1`.
The arguments represent `w, w_x, z1_x, z1_xx, z2_x, z2_xx,
q-qStar, q_x, z_x, z_xx`. -/
def paper3EliminatedFluxRemainderDerivativeValue
    (uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx : ℝ) : ℝ :=
  wx * qStar * z1x + w * qStar * z1xx +
    wx * qStar * z2x + (uStar + w) * qStar * z2xx +
      wx * qDiff * zx + (uStar + w) * qx * zx +
        (uStar + w) * qDiff * zxx
/-- Three-term physical flux remainder written as functions of space. -/
def paper3EliminatedFluxRemainderThreeTermProfile
    (uStar qStar : ℝ)
    (w z1x z2x q zx : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * qStar * z1x x +
    (uStar + w x) * qStar * z2x x +
      (uStar + w x) * (q x - qStar) * zx x
/-- Exact product-rule derivative of the three-term eliminated remainder. -/
theorem paper3EliminatedFluxRemainderThreeTermProfile_hasDerivAt
    {uStar qStar x w0 wx0 z1x0 z1xx0 z2x0 z2xx0 q0 qx0 zx0 zxx0 : ℝ}
    {w z1x z2x q zx : ℝ → ℝ}
    (hw : HasDerivAt w wx0 x)
    (hz1 : HasDerivAt z1x z1xx0 x)
    (hz2 : HasDerivAt z2x z2xx0 x)
    (hq : HasDerivAt q qx0 x)
    (hz : HasDerivAt zx zxx0 x)
    (hw0 : w x = w0) (hz1x0 : z1x x = z1x0)
    (hz2x0 : z2x x = z2x0) (hq0 : q x = q0) (hzx0 : zx x = zx0) :
    HasDerivAt
      (paper3EliminatedFluxRemainderThreeTermProfile
        uStar qStar w z1x z2x q zx)
      (paper3EliminatedFluxRemainderDerivativeValue
        uStar qStar w0 wx0 z1x0 z1xx0 z2x0 z2xx0
          (q0 - qStar) qx0 zx0 zxx0) x := by
  unfold paper3EliminatedFluxRemainderThreeTermProfile
    paper3EliminatedFluxRemainderDerivativeValue
  refine (((hw.mul_const qStar).mul hz1).add
      ((((hasDerivAt_const x uStar).add hw).mul_const qStar).mul hz2) |>.add
        ((((hasDerivAt_const x uStar).add hw).mul
          (hq.sub_const qStar)).mul hz)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, hw0, hz1x0, hz2x0, hq0, hzx0]
  ring
/-- Route-(a) constants: the three second-derivative factors remain in `L²`
instead of being replaced by false pointwise `C²` bounds. -/
structure EliminatedFluxDerivativeExpansionBounds where
  M : ℝ
  L : ℝ
  U : ℝ
  Cz1x : ℝ
  Cz2x : ℝ
  Cq : ℝ
  Cqx : ℝ
  Czx : ℝ
  M_nonneg : 0 ≤ M
  M_le_one : M ≤ 1
  L_nonneg : 0 ≤ L
  L_le_M : L ≤ M
  U_nonneg : 0 ≤ U
  Cz1x_nonneg : 0 ≤ Cz1x
  Cz2x_nonneg : 0 ≤ Cz2x
  Cq_nonneg : 0 ≤ Cq
  Cqx_nonneg : 0 ≤ Cqx
  Czx_nonneg : 0 ≤ Czx
def eliminatedFluxDerivativeExpansionConstant
    (H : EliminatedFluxDerivativeExpansionBounds) (qStar : ℝ) : ℝ :=
  |qStar| * H.Cz1x + |qStar| * H.Cz2x +
    H.Cq * H.Czx + H.U * H.Cqx * H.Czx
theorem eliminatedFluxDerivativeExpansionConstant_nonneg
    (H : EliminatedFluxDerivativeExpansionBounds) (qStar : ℝ) :
    0 ≤ eliminatedFluxDerivativeExpansionConstant H qStar := by
  unfold eliminatedFluxDerivativeExpansionConstant
  have h1 : 0 ≤ |qStar| * H.Cz1x :=
    mul_nonneg (abs_nonneg _) H.Cz1x_nonneg
  have h2 : 0 ≤ |qStar| * H.Cz2x :=
    mul_nonneg (abs_nonneg _) H.Cz2x_nonneg
  have h3 : 0 ≤ H.Cq * H.Czx :=
    mul_nonneg H.Cq_nonneg H.Czx_nonneg
  have h4 : 0 ≤ H.U * H.Cqx * H.Czx :=
    mul_nonneg (mul_nonneg H.U_nonneg H.Cqx_nonneg) H.Czx_nonneg
  exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
end
end Chemotaxis.Paper3
end


