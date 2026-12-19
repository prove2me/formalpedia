-- Prove2me | Definitions.hex_65.hex_4c.Def_InventoryExperimentBias_AssumptionEight
-- name    : InventoryExperimentBias_AssumptionEight
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T18:08:36.325397+00:00
-- url     : https://prove2.me/theorems/654ca455-3842-5b3f-921e-3e6d7bdc3bd3
-- title:
--   Assumption 8 — limiting KKT multiplier
-- statement:
--   The limiting slack is $\psi_t(\lambda)=\mu_0+k_t(\lambda)-\beta_0$. Its nonpositive set in $[0,m_*)$ is nonempty, $\lambda_t^*$ is its infimum below $m_*$, and the exact binding and slack unique-crossing alternatives hold.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 8, p. 13

import Definitions.hex_96.hex_10.Def_InventoryExperimentBias_AssumptionSeven

namespace InventoryExperimentBias

universe u

/-- The limiting capacity slack `psi_t(lambda)`. -/
def psi {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (A6 : AssumptionSix D) (A7 : AssumptionSeven D)
    (t : Fin T) (lambda : ℝ) : ℝ := A6.mu0 + A7.k t lambda - A6.beta0

/-- The source-constructed limiting multiplier, an infimum over the half-open margin interval. -/
noncomputable def lambdaStar {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (A6 : AssumptionSix D) (A7 : AssumptionSeven D)
    (t : Fin T) : ℝ :=
  sInf {lambda : ℝ | 0 ≤ lambda ∧ lambda < mStar D ∧ psi A6 A7 t lambda ≤ 0}

/-- Assumption 8: nonempty crossing set and the exact binding/slack unique-crossing alternatives. -/
def AssumptionEight {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (A6 : AssumptionSix D) (A7 : AssumptionSeven D) : Prop :=
  ∀ t,
    {lambda : ℝ | 0 ≤ lambda ∧ lambda < mStar D ∧ psi A6 A7 t lambda ≤ 0}.Nonempty ∧
    lambdaStar A6 A7 t < mStar D ∧
    ((0 < psi A6 A7 t 0 ∧
      (∀ lambda, 0 ≤ lambda → lambda < lambdaStar A6 A7 t → 0 < psi A6 A7 t lambda) ∧
      (∀ lambda, lambdaStar A6 A7 t < lambda → lambda < mStar D → psi A6 A7 t lambda < 0)) ∨
     (psi A6 A7 t 0 ≤ 0 ∧ lambdaStar A6 A7 t = 0 ∧
      ∀ lambda, 0 < lambda → lambda < mStar D → psi A6 A7 t lambda < 0))

end InventoryExperimentBias


