-- Prove2me | Definitions.hex_66.hex_c0.Def_InventoryExperimentBias_ScenarioOne
-- name    : InventoryExperimentBias_ScenarioOne
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:05:23.299017+00:00
-- url     : https://prove2.me/theorems/66c0006e-a4fe-5a33-a840-2e9e77bc93e9
-- title:
--   Scenario 1 — affine downward forecast bias
-- statement:
--   Control and treatment forecast means are $\mu_{n,t}+\Delta_0\alpha_{n,t}$ and $\mu_{n,t}+\Delta_1\alpha_{n,t}$ with $\Delta_0<\Delta_1\le0$, with the estimated range equal to the true range. The data include the affine KKT solution (multiplier and base stocks) for every common error parameter $\Delta$; the true-demand multiplier $\lambda^*_t$ is that solution at $\Delta=0$. The Appendix A quantities $A_1,A_2,C,\beta,\gamma,\theta,\kappa$ are defined exactly.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Scenario 1, p. 9; Equations (9) and (17), pp. 26 and 32

import Definitions.hex_b1.hex_0c.Def_InventoryExperimentBias_Experiment

open MeasureTheory
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- Scenario 1: deterministic affine mean errors `Delta_0 < Delta_1 <= 0`, with the estimated
range equal to the true range. -/
structure ScenarioOneData {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (R : InventoryRun M Omega) where
  uniform : UniformDemandPolicyData R
  policy : IsUniformDemandPolicy uniform
  Delta0 : ℝ
  Delta1 : ℝ
  Delta0_lt_Delta1 : Delta0 < Delta1
  Delta1_nonpos : Delta1 ≤ 0
  forecast_affine : ∀ W n t,
    uniform.forecastMean W n t = uniform.trueMean n t +
      (if W n t then Delta1 else Delta0) * uniform.range n t
  multiplierAt : ℝ → Fin T → ℝ
  stockAt : ℝ → Fin N → Fin T → ℝ
  multiplierAt_nonneg : ∀ Delta t, 0 ≤ multiplierAt Delta t
  stockAt_affine : ∀ Delta n t,
    stockAt Delta n t = uniform.trueMean n t + uniform.range n t *
      (Delta + 2 * M.criticalRatio n - 1 -
        2 * M.inverseTotalMargin n * multiplierAt Delta t)
  stockAt_capacity : ∀ Delta t, (∑ n, stockAt Delta n t) ≤ M.capacity
  stockAt_complementary : ∀ Delta t,
    multiplierAt Delta t * (M.capacity - ∑ n, stockAt Delta n t) = 0
  positiveReward_integrable : ∀ W n t,
    Integrable (fun omega => M.positiveReward n (R.orderUpTo W n t omega) (R.demand n t omega)) R.P
  leftover_integrable : ∀ W n t,
    Integrable (fun omega => max (R.orderUpTo W n t omega - R.demand n t omega) 0) R.P

/-- The true-demand myopic KKT multiplier `λ*_t`: the common-error KKT multiplier at `Δ = 0`,
where the forecast mean equals the true mean (Appendix A.3, Case 1/Case 2 and equation (7)). -/
def ScenarioOneData.trueMultiplier {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R) (t : Fin T) : ℝ :=
  S.multiplierAt 0 t

/-- Mission-level name for the complete Scenario 1 data. -/
abbrev ScenarioOne := @ScenarioOneData

/-- Expected `R⁺` at the policy's base stock for a fixed assignment. -/
noncomputable def expectedPositiveRewardAt {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (W : Assignment N T) (n : Fin N) (t : Fin T) : ℝ :=
  ∫ omega, M.positiveReward n (R.orderUpTo W n t omega) (R.demand n t omega) ∂(R.P)

/-- Expected leftover at the policy's base stock for a fixed assignment. -/
noncomputable def expectedLeftoverAt {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (W : Assignment N T) (n : Fin N) (t : Fin T) : ℝ :=
  ∫ omega, max (R.orderUpTo W n t omega - R.demand n t omega) 0 ∂(R.P)

/-- The expected `R⁺` contrast under the two global assignments. -/
noncomputable def globalRplusContrast {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R) : ℝ :=
  (∑ n : Fin N, ∑ t : Fin T,
    (expectedPositiveRewardAt S (globalAssignment N T true) n t -
      expectedPositiveRewardAt S (globalAssignment N T false) n t)) / ((N : ℝ) * T)

/-- Theorem 1's negative expected-leftover expression. -/
noncomputable def swBiasFormula {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R) : ℝ :=
  -(∑ n : Fin N, ∑ t : Fin T,
      if t.val + 1 < T then M.orderCost n *
        (expectedLeftoverAt S (globalAssignment N T true) n t -
          expectedLeftoverAt S (globalAssignment N T false) n t) else 0) /
    ((N : ℝ) * T)

/-- The two conditional `R⁺` contrasts appearing in Theorems 2 and 3. -/
noncomputable def conditionalRplusFormula {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (E : Experiment N T) (weight : Assignment N T → ℝ) : ℝ :=
  (∑ n : Fin N, ∑ t : Fin T, (
    (conditionalAssignmentExpectation E weight n t true
        (fun W => expectedPositiveRewardAt S W n t) -
      expectedPositiveRewardAt S (globalAssignment N T true) n t) -
    (conditionalAssignmentExpectation E weight n t false
        (fun W => expectedPositiveRewardAt S W n t) -
      expectedPositiveRewardAt S (globalAssignment N T false) n t))) / ((N : ℝ) * T)

/-- The conditional leftover contrast in Theorem 3, only through period `T-1`. -/
noncomputable def conditionalLeftoverFormula {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (E : Experiment N T) (weight : Assignment N T → ℝ) : ℝ :=
  (∑ n : Fin N, ∑ t : Fin T,
    if t.val + 1 < T then M.orderCost n *
      (conditionalAssignmentExpectation E weight n t true (fun W => expectedLeftoverAt S W n t) -
       conditionalAssignmentExpectation E weight n t false (fun W => expectedLeftoverAt S W n t))
    else 0) / ((N : ℝ) * T)

/-- The exact structural alternative of Lemma 1 at one error parameter and period. -/
def StructuralCase {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (Delta : ℝ) (t : Fin T) : Prop :=
  (S.multiplierAt Delta t = 0 ∧ (∑ n, S.stockAt Delta n t) ≤ M.capacity) ∨
  (0 < S.multiplierAt Delta t ∧
    (∀ n, S.multiplierAt Delta t < M.margin n) ∧
    ∀ n, S.uniform.trueMean n t - S.uniform.range n t < S.stockAt Delta n t)

/-- A common lower endpoint is the maximum of the period-specific endpoints. -/
def IsCommonLower {T : ℕ} (threshold : Fin T → ℝ) (common : ℝ) : Prop :=
  (∀ t, threshold t ≤ common) ∧ ∃ t, threshold t = common

/-- `A_{1,t}` from Appendix A.3. -/
noncomputable def A1 {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (t : Fin T) : ℝ :=
  ∑ n : Fin N, 2 * S.uniform.range n t * M.inverseTotalMargin n

/-- `A_{2,t}` from Appendix A.3. -/
noncomputable def A2 {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (t : Fin T) : ℝ :=
  ∑ n : Fin N, S.uniform.range n t

/-- `C_t` from Appendix A.3. -/
noncomputable def Cterm {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (t : Fin T) : ℝ :=
  (∑ n : Fin N, (S.uniform.trueMean n t + S.uniform.range n t *
    (2 * M.criticalRatio n - 1))) - M.capacity

/-- `beta_{n,t}` in equation (9). -/
noncomputable def beta {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (n : Fin N) (t : Fin T) : ℝ :=
  1 - 2 * M.inverseTotalMargin n * A2 S t / A1 S t

/-- `gamma_{n,t}` in equation (9). -/
noncomputable def gamma {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (n : Fin N) (t : Fin T) : ℝ :=
  2 * M.criticalRatio n - 1 - 2 * M.inverseTotalMargin n * Cterm S t / A1 S t

/-- Equation (17): `theta_t`. -/
noncomputable def theta {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (t : Fin T) : ℝ :=
  -(1 / 2 : ℝ) * ∑ n : Fin N,
    M.orderCost n * S.uniform.range n t * (beta S n t) ^ 2

/-- Equation (17): `kappa_t`. -/
noncomputable def kappa {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R)
    (t : Fin T) : ℝ :=
  -(1 / 2 : ℝ) * ∑ n : Fin N,
    M.orderCost n * S.uniform.range n t * beta S n t * (gamma S n t + 1)

end InventoryExperimentBias


