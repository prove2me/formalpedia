-- Prove2me | Definitions.hex_ad.hex_80.Def_Chemotaxis_Paper2_IntervalBFormLinearDriftComparisonRegular
-- name    : Chemotaxis_Paper2_IntervalBFormLinearDriftComparisonRegular
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:20.193399+00:00
-- url     : https://prove2.me/theorems/ad805433-b7bb-534c-8fe1-930d84e1d0ad
-- title:
--   Regular comparison for the linear Neumann drift and reaction equation
-- statement:
--   The definitions introduce uniform boundedness on $[0,T]\times[0,1]$, meaning that one constant $M\ge0$ bounds the absolute value at every point of the strip. The coefficient assumptions require bounded drift $B$, bounded reaction coefficient $C$, and a uniform Lipschitz bound for the map $z\mapsto C(t,x)z$ on the strip. The classical subsolution and supersolution conditions use continuity on the closed strip, time differentiability for $0<t<T$ and $x\in[0,1]$, and homogeneous Neumann boundary data. For $0<t<T$ and $0<x<1$, their respective residual conditions are
--
--   $$
--   w_t-w_{xx}-B w_x-Cw\le0,
--   \qquad
--   u_t-u_{xx}-B u_x-Cu\ge0.
--   $$
--
--   An auxiliary construction combines the subsolution regularity with its residual inequality. The comparison property quantifies over candidate subsolutions $w$, requires $T>0$ and the stated coefficient and supersolution conditions, and prescribes $u(0,x)=u_0(x)$ for every $x\in[0,1]$. The excerpt ends before the full comparison statement and does not display all regularity clauses.
--
--   These definitions specify the coefficient, regularity, boundary, and initial-trace conditions used to formulate classical comparison on the interval.
-- source:
--   Chemotaxis/Paper2/IntervalBFormLinearDriftComparisonRegular.lean, lines 10-132, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1e.hex_fb.Def_Chemotaxis_PDE_ParabolicMaxPrinciple
import Definitions.hex_c2.hex_1b.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatSubsolution
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Boundedness on the finite Neumann strip `[0,T] × [0,1]`. -/
def BoundedOnIntervalStrip (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u t x| ≤ M
/-- Coefficient assumptions for the interval linear drift-reaction operator.

The reaction entry is the uniform Lipschitz bound for
`z ↦ C t x * z` on the strip. -/
structure NeumannLinearDriftCoefficientsRegular
    (T : ℝ) (B C : ℝ → ℝ → ℝ) : Prop where
  drift_bounded : BoundedOnIntervalStrip T B
  reaction_bounded : BoundedOnIntervalStrip T C
  reaction_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ⦃t x a b : ℝ⦄,
        t ∈ Set.Icc (0 : ℝ) T →
          x ∈ Set.Icc (0 : ℝ) 1 →
            |C t x * a - C t x * b| ≤ L * |a - b|
/-- Regularity fields shared by classical interval subsolutions. -/
structure NeumannLinearDriftSubSolutionRegularity
    (T : ℝ) (_B _C : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun τ : ℝ => w τ x)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dt w t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun y : ℝ => w t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt
          (fun y : ℝ => Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dxx w t x) x
  neumann :
    ∀ t, 0 < t → t < T →
      Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t 0 = 0 ∧
        Chemotaxis.PDE.ParabolicMaxPrinciple.dx w t 1 = 0
  bounded : BoundedOnIntervalStrip T w
/-- Classical interval subsolution of
`w_t = w_xx + B w_x + C w` with homogeneous Neumann data. -/
structure IsClassicalNeumannLinearDriftSubSolution
    (T : ℝ) (B C : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop
    extends NeumannLinearDriftSubSolutionRegularity T B C w where
  pde_le :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        neumannLinearDriftResidual B C w t x ≤ 0
/-- Classical interval supersolution of
`u_t = u_xx + B u_x + C u` with homogeneous Neumann data. -/
structure IsClassicalNeumannLinearDriftSuperSolution
    (T : ℝ) (B C : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuousOn_rect :
    ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  time_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun τ : ℝ => u τ x)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dt u t x) t
  space_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (fun y : ℝ => u t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t x) x
  space_second_hasDerivAt :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt
          (fun y : ℝ => Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t y)
          (Chemotaxis.PDE.ParabolicMaxPrinciple.dxx u t x) x
  pde_ge :
    ∀ ⦃t x : ℝ⦄,
      0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
        0 ≤ neumannLinearDriftResidual B C u t x
  neumann :
    ∀ t, 0 < t → t < T →
      Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t 0 = 0 ∧
        Chemotaxis.PDE.ParabolicMaxPrinciple.dx u t 1 = 0
  bounded : BoundedOnIntervalStrip T u
/-- Regular, non-bare Neumann comparison interface for the interval
drift-reaction equation. -/
def NeumannLinearDriftComparisonRegular
    (T : ℝ) (B C : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ → ℝ,
    0 < T →
    NeumannLinearDriftCoefficientsRegular T B C →
    IsClassicalNeumannLinearDriftSuperSolution T B C u →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, u 0 x = u₀ x) →
    IsClassicalNeumannLinearDriftSubSolution T B C w →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, w 0 x ≤ u₀ x) →
    ∀ t x, 0 < t → t < T → x ∈ Set.Icc (0 : ℝ) 1 →
      w t x ≤ u t x
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


