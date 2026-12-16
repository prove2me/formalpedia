-- Prove2me | Definitions.hex_24.hex_e4.Def_Chemotaxis_Paper1_Theorem12MovingFrameEnergyBounds
-- name    : Chemotaxis_Paper1_Theorem12MovingFrameEnergyBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:37:01.075978+00:00
-- url     : https://prove2.me/theorems/24e47797-93cf-54c1-af55-34964bd64746
-- title:
--   Moving-frame Cauchy slices and a uniform Hölder coefficient
-- statement:
--   For bounded uniformly continuous initial data on $\mathbb R$ and any real speed $c$ and time $t$, the moving population slice $u_c(t,x)=u(t,x+ct)$ is bounded and uniformly continuous in $x$. Under the parameter conditions for the whole-line Cauchy ceiling and for nonnegative initial data, the moving signal slice at every $t\ge0$ satisfies
--   $$
--   v_c(t,\cdot)=\mathcal E[u_c(t,\cdot)],
--   $$
--   where $\mathcal E$ is the whole-line elliptic signal map with the population slice held fixed. These are auxiliary facts. A separate definition introduces a positive-time spatial Hölder coefficient uniform over restart data with a common norm ceiling $M$. The supplied part specifies the quantities $M^{m+\gamma}$ and $M+M(1+M^\alpha)$ and the heat contribution $\max\{2Ca^{-1/2}/\sqrt{4\pi},2C\}$. The full coefficient is not supplied.
--
--   The slice properties identify the bounded uniformly continuous population space and the associated elliptic signal in the moving frame. The Hölder coefficient provides a common regularity constant for restarts under the same norm ceiling.
-- source:
--   Chemotaxis/Paper1/Theorem12MovingFrameEnergyBounds.lean, lines 22-108, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyGlobal_coMoving_slice_isCUnifBdd
    (p : CMParams) (u₀ : WholeLineBUC) (c t : ℝ) :
    IsCUnifBdd (coMovingPath c (wholeLineCauchyGlobalU p u₀) t) := by
  apply isCUnifBdd_comp_add_const
  exact WholeLineBUC.isCUnifBdd (wholeLineCauchyGlobalBUC p u₀ t)
theorem wholeLineCauchyGlobal_coMovingV_eq_frozenElliptic
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    coMovingPath c (wholeLineCauchyGlobalV p u₀) t =
      frozenElliptic p
        (coMovingPath c (wholeLineCauchyGlobalU p u₀) t) := by
  have huC : IsCUnifBdd (wholeLineCauchyGlobalU p u₀ t) :=
    WholeLineBUC.isCUnifBdd (wholeLineCauchyGlobalBUC p u₀ t)
  have hu0 : ∀ x, 0 ≤ wholeLineCauchyGlobalU p u₀ t x :=
    fun x => wholeLineCauchyGlobal_nonnegative p hregime u₀ hu₀ ht x
  change
    (fun x => frozenElliptic p (wholeLineCauchyGlobalU p u₀ t)
        (x + c * t)) =
      frozenElliptic p
        (fun x => wholeLineCauchyGlobalU p u₀ t (x + c * t))
  exact (frozenElliptic_comp_add_const_fun p huC hu0 (c * t)).symm
/-- A datum-uniform version of the explicit positive-time slice Holder
coefficient.  It is used with a common norm ceiling for every restart datum. -/
def wholeLineCauchySliceHolderWindowConst
    (p : CMParams) (M C a b theta : ℝ) : ℝ :=
  let MF : ℝ := M ^ p.m * M ^ p.γ
  let MR : ℝ := M + M * (1 + M ^ p.α)
  let Hheat : ℝ := max
    ((2 / Real.sqrt (4 * Real.pi)) * C * a ^ (-(1 / 2 : ℝ)))
    (2 * C)
  let Hgrad : ℝ :=
    (2 : ℝ) ^ (1 - theta) *
      ((5 * Real.sqrt 2 / 2) ^ theta *
        (2 / Real.sqrt (4 * Real.pi)) ^ (1 - theta)) *
      MF * (b ^ ((1 - theta) / 2 : ℝ) / ((1 - theta) / 2))
  let Hvalue : ℝ := max
    ((2 / Real.sqrt (4 * Real.pi)) * MR * (2 * Real.sqrt b))
    (2 * (MR * b))
  Hheat + |p.χ| * Hgrad + Hvalue
end Chemotaxis.Paper1
end
end


