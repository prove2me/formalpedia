-- Prove2me | Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine
-- name    : InventoryExperimentBias_ScenarioTwoAffine
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T18:09:55.74448+00:00
-- url     : https://prove2.me/theorems/a3288241-2cff-5d3f-b7e5-155ff6eaa3a3
-- title:
--   Appendix B.1 — limiting stock and envelope conditions
-- statement:
--   The limiting stock $X_{n,t}(w)$ uses $\lambda_t^*$. Appendix B.1's $A_t^{(N)}$, $C_t^{(N)}$, multiplier envelope, upper and lower target envelopes, and the uniform inequalities (26)--(28) are defined exactly.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Scenario 2, p. 12; Appendix B.1, pp. 37-38

import Definitions.hex_65.hex_4c.Def_InventoryExperimentBias_AssumptionEight

namespace InventoryExperimentBias

universe u

/-- The deterministic limiting affine response `X_{n,t}(w)`. -/
noncomputable def limitStock {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D)
    (n : ℕ) (t : Fin T) (w : Bool) (omega : Omega) : ℝ :=
  D.trueMean n t + S.error w n t omega + D.range n t *
    (2 * ((D.price n - D.orderCost n) /
      (D.price n - D.orderCost n + D.holdingCost n) -
      (D.price n - D.orderCost n + D.holdingCost n)⁻¹ * lambdaStar A6 A7 t) - 1)

/-- `A_t^(N)` in Appendix B.1. -/
noncomputable def envelopeA {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (N : ℕ) (t : Fin T) : ℝ :=
  (2 / (N : ℝ)) * ∑ n : Fin N,
    D.range n.val t * (finiteSystem D N).inverseTotalMargin n

/-- `C_t^(N)` in Appendix B.1. -/
noncomputable def envelopeC {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (N : ℕ) (t : Fin T) : ℝ :=
  (∑ n : Fin N, (D.trueMean n.val t + D.range n.val t *
    (2 * (finiteSystem D N).criticalRatio n - 1))) / (N : ℝ) - D.capacity N / (N : ℝ)

/-- The upper envelope `bar-lambda_t^(N)(eta)`. -/
noncomputable def envelopeMultiplier {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (N : ℕ) (t : Fin T) (eta : ℝ) : ℝ :=
  max ((envelopeC D N t + eta) / envelopeA D N t) 0

/-- The upper target envelope in Appendix B.1. -/
noncomputable def upperTargetEnvelope {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (n : ℕ) (t : Fin T) (eta : ℝ) : ℝ :=
  D.trueMean n t + eta + D.range n t *
    (2 * ((D.price n - D.orderCost n) /
      (D.price n - D.orderCost n + D.holdingCost n)) - 1)

/-- The lower target envelope in Appendix B.1. -/
noncomputable def lowerTargetEnvelope {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (N : ℕ) (n : ℕ) (t : Fin T) (eta : ℝ) : ℝ :=
  D.trueMean n t - eta + D.range n t *
    (2 * ((D.price n - D.orderCost n) /
      (D.price n - D.orderCost n + D.holdingCost n)) - 1 -
      2 * (D.price n - D.orderCost n + D.holdingCost n)⁻¹ *
        envelopeMultiplier D N t eta)

/-- Conditions (26)--(28), uniformly over all positive finite systems, items and periods. -/
def EnvelopeConditions {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (eta : ℝ) : Prop :=
  0 < eta ∧
  (∀ N, 0 < N → ∀ t n,
    envelopeMultiplier D N t eta < (finiteSystem D N).margin n) ∧
  (∀ N, 0 < N → ∀ (n : Fin N) (t : Fin T) (hnext : t.val + 1 < T),
    upperTargetEnvelope D n.val t eta -
      lowerTargetEnvelope D N n.val ⟨t.val + 1, hnext⟩ eta ≤
        D.trueMean n.val t - D.range n.val t) ∧
  ∀ n t, 0 ≤ D.trueMean n t - D.range n t - eta

/-- Mission-level alias for the limiting affine stock response. -/
noncomputable abbrev ScenarioTwoAffine {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) := limitStock S A6 A7

end InventoryExperimentBias


