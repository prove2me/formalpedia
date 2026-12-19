-- Prove2me | Definitions.hex_78.hex_3f.Def_InventoryExperimentBias_ScenarioTwo
-- name    : InventoryExperimentBias_ScenarioTwo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:20:01.760842+00:00
-- url     : https://prove2.me/theorems/783f9364-d58d-527c-83ab-5240cc7596fe
-- title:
--   Scenario 2 — finite systems with convex-order forecast improvement
-- statement:
--   A fixed finite horizon is paired with an infinite item sequence and its first-$N$ systems. Forecast means are true means plus random errors; errors are centered and treatment is dominated by control in convex order against every integrable convex loss. Predictive multipliers, base stocks, assignments, inventory paths, and all three design biases are constructed from these primitives.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Scenario 2, p. 12

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- Infinite item sequence underlying the fixed-horizon mean-field systems. -/
structure MeanFieldPrimitives (T : ℕ) (Omega : Type u) [MeasurableSpace Omega] where
  P : Measure Omega
  probability : IsProbabilityMeasure P
  capacity : ℕ → ℝ
  price : ℕ → ℝ
  orderCost : ℕ → ℝ
  holdingCost : ℕ → ℝ
  price_gt_cost : ∀ n, orderCost n < price n
  orderCost_nonneg : ∀ n, 0 ≤ orderCost n
  holdingCost_nonneg : ∀ n, 0 ≤ holdingCost n
  trueMean : ℕ → Fin T → ℝ
  range : ℕ → Fin T → ℝ
  range_pos : ∀ n t, 0 < range n t
  demand : ℕ → Fin T → Omega → ℝ
  demandLaw : ∀ n t, HasUniformLaw P (demand n t) (trueMean n t) (range n t)
  centeredDemand : ℕ → Fin T → Omega → ℝ
  centeredDemand_eq : ∀ n t omega, centeredDemand n t omega = demand n t omega - trueMean n t

attribute [instance] MeanFieldPrimitives.probability

/-- The first `N` items of the mean-field sequence. -/
def finiteSystem {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (N : ℕ) : System N T where
  capacity := D.capacity N
  price n := D.price n.val
  orderCost n := D.orderCost n.val
  holdingCost n := D.holdingCost n.val
  price_gt_cost n := D.price_gt_cost n.val
  orderCost_nonneg n := D.orderCost_nonneg n.val
  holdingCost_nonneg n := D.holdingCost_nonneg n.val

/-- Scenario 2 finite systems, forecast errors, policies and experimental outcomes. Randomization
is an independent finite outer law, so it is structurally a product with the exogenous measure. -/
structure ScenarioTwoData {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) where
  run : (N : ℕ) → InventoryRun (finiteSystem D N) Omega
  run_valid : ∀ N, IsInventoryRun (run N)
  run_measure : ∀ N, (run N).P = D.P
  run_demand : ∀ N (n : Fin N) t, (run N).demand n t = D.demand n.val t
  error : Bool → ℕ → Fin T → Omega → ℝ
  predictiveMultiplier : (N : ℕ) → Assignment N T → Fin T → Omega → ℝ
  predictiveStock : (N : ℕ) → Assignment N T → Fin N → Fin T → Omega → ℝ
  predictiveMultiplier_measurable : ∀ N W t, Measurable (predictiveMultiplier N W t)
  predictiveStock_measurable : ∀ N W n t, Measurable (predictiveStock N W n t)
  stock_is_run : ∀ N W n t omega,
    predictiveStock N W n t omega = (run N).orderUpTo W n t omega
  stock_policy : ∀ N W n t omega,
    predictiveStock N W n t omega = max ((run N).inventory W n t.val omega)
      (D.trueMean n.val t + error (W n t) n.val t omega + D.range n.val t *
        (2 * ((finiteSystem D N).criticalRatio n -
          (finiteSystem D N).inverseTotalMargin n * predictiveMultiplier N W t omega) - 1))
  multiplier_nonneg : ∀ N W t omega, 0 ≤ predictiveMultiplier N W t omega
  capacity : ∀ N W t omega, (∑ n, predictiveStock N W n t omega) ≤ D.capacity N
  complementary_slackness : ∀ N W t omega,
    predictiveMultiplier N W t omega *
      (D.capacity N - ∑ n, predictiveStock N W n t omega) = 0
  p : ℝ
  p_pos : 0 < p
  p_lt_one : p < 1
  assignment : (N : ℕ) → Omega → Assignment N T
  assignment_measurable : ∀ N, Measurable (assignment N)
  assignment_marginal : ∀ N (n : Fin N) t,
    D.P {omega | (assignment N omega) n t = true} = ENNReal.ofReal p

/-- Mission-level name for the finite-system Scenario 2 data. -/
abbrev ScenarioTwoModel := @ScenarioTwoData

/-- The experiment with the common Scenario 2 marginal. -/
def ScenarioTwoData.experiment {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N : ℕ) : Experiment N T where
  p := S.p
  p_pos := S.p_pos
  p_lt_one := S.p_lt_one

/-- Treatment forecast errors are below control errors in convex order. Integrability of both
composed convex losses is explicit, so no nonintegrable Bochner integral is read as zero. -/
def ConvexOrder {Omega : Type u} [MeasurableSpace Omega] (P : Measure Omega)
    (X Y : Omega → ℝ) : Prop :=
  Integrable X P ∧ Integrable Y P ∧
    ∀ phi : ℝ → ℝ, ConvexOn ℝ Set.univ phi →
      Integrable (fun omega => phi (X omega)) P →
      Integrable (fun omega => phi (Y omega)) P →
      (∫ omega, phi (X omega) ∂P) ≤ ∫ omega, phi (Y omega) ∂P

/-- Scenario 2's centered errors and dispersion improvement. -/
def ScenarioTwo {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) : Prop :=
  (∀ w n t, Integrable (S.error w n t) D.P ∧ ∫ omega, S.error w n t omega ∂D.P = 0) ∧
  ∀ n t, ConvexOrder D.P (S.error true n t) (S.error false n t)

/-- Scenario 2's version of Assumption 1, uniformly over finite systems, assignments and error
realizations: nonnegative estimated supports and no adjacent-period affine-target overshoot. -/
def MeanFieldAssumptionOne {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) : Prop :=
  (∀ (N : ℕ) (W : Assignment N T) (n : Fin N) (t : Fin T) omega,
    0 ≤ D.trueMean n.val t + S.error (W n t) n.val t omega - D.range n.val t) ∧
  ∀ (N : ℕ) (W : Assignment N T) (n : Fin N) (t : Fin T)
      (hnext : t.val + 1 < T) omega,
    (D.trueMean n.val t + S.error (W n t) n.val t omega + D.range n.val t *
      (2 * ((finiteSystem D N).criticalRatio n -
        (finiteSystem D N).inverseTotalMargin n * S.predictiveMultiplier N W t omega) - 1)) -
    (D.trueMean n.val ⟨t.val + 1, hnext⟩ +
      S.error (W n ⟨t.val + 1, hnext⟩) n.val ⟨t.val + 1, hnext⟩ omega +
      D.range n.val ⟨t.val + 1, hnext⟩ *
        (2 * ((finiteSystem D N).criticalRatio n -
          (finiteSystem D N).inverseTotalMargin n *
            S.predictiveMultiplier N W ⟨t.val + 1, hnext⟩ omega) - 1)) ≤
      D.trueMean n.val t - D.range n.val t

/-- GTE in the `N`-item Scenario 2 system. -/
noncomputable def scenarioTwoGTE {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N : ℕ) : ℝ := gte (S.run N)

/-- SW bias in the `N`-item Scenario 2 system. -/
noncomputable def scenarioTwoSWBias {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N : ℕ) : ℝ :=
  designBias (S.experiment N) (S.run N) (swWeight N T S.p)

/-- IR bias in the `N`-item Scenario 2 system. -/
noncomputable def scenarioTwoIRBias {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N : ℕ) : ℝ :=
  designBias (S.experiment N) (S.run N) (irWeight N T S.p)

/-- PR bias in the `N`-item Scenario 2 system. -/
noncomputable def scenarioTwoPRBias {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N : ℕ) : ℝ :=
  designBias (S.experiment N) (S.run N) (prWeight N T S.p)

/-- Predictive multiplier evaluated at the random assignment vector. -/
noncomputable def randomMultiplier {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N : ℕ) (t : Fin T)
    (omega : Omega) : ℝ := S.predictiveMultiplier N (S.assignment N omega) t omega

/-- Predictive base stock for a fixed natural item; the arbitrary finite prefix with `n >= N`
is zero and therefore does not affect an `N -> infinity` statement. -/
noncomputable def randomStock {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (N n : ℕ) (t : Fin T)
    (omega : Omega) : ℝ :=
  if hn : n < N then S.predictiveStock N (S.assignment N omega) ⟨n, hn⟩ t omega else 0

/-- Multiplier under a deterministic triangular array of assignment vectors. -/
noncomputable def deterministicMultiplier {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (A : (N : ℕ) → Assignment N T) (N : ℕ) (t : Fin T) : Omega → ℝ :=
  fun omega => S.predictiveMultiplier N (A N) t omega

/-- Base stock under a deterministic triangular array of assignment vectors. -/
noncomputable def deterministicStock {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (A : (N : ℕ) → Assignment N T) (N n : ℕ) (t : Fin T) (omega : Omega) : ℝ :=
  if hn : n < N then S.predictiveStock N (A N) ⟨n, hn⟩ t omega else 0

end InventoryExperimentBias


