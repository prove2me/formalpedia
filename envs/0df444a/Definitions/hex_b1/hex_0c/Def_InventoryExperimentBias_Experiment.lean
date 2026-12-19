-- Prove2me | Definitions.hex_b1.hex_0c.Def_InventoryExperimentBias_Experiment
-- name    : InventoryExperimentBias_Experiment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:02:44.551054+00:00
-- url     : https://prove2.me/theorems/b10cc5c5-bf13-5bab-9057-bce27938302e
-- title:
--   Section 3 — GTE, IPW estimator and SW/IR/PR designs
-- statement:
--   An experiment has marginal treatment probability $p\in(0,1)$. GTE compares expected total reward under global treatment and global control; the Horvitz--Thompson estimator and bias use the paper's normalization. SW shares one independent draw across items in a period, IR shares one across periods for an item, and PR draws every item-period cell independently.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Section 3, pp. 7-8

import Definitions.hex_46.hex_18.Def_InventoryExperimentBias_UniformDemandPolicy

open MeasureTheory
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- Bernoulli mass at a Boolean value. -/
noncomputable def bernoulliMass (p : ℝ) (w : Bool) : ℝ := if w then p else 1 - p

/-- Switchback randomization: one independent draw per period, shared by all items. -/
noncomputable def swWeight (N T : ℕ) (p : ℝ) (W : Assignment N T) : ℝ :=
  ∑ z : Fin T → Bool,
    (∏ t, bernoulliMass p (z t)) * if W = (fun _ t => z t) then 1 else 0

/-- Item-level randomization: one independent draw per item, shared by all periods. -/
noncomputable def irWeight (N T : ℕ) (p : ℝ) (W : Assignment N T) : ℝ :=
  ∑ z : Fin N → Bool,
    (∏ n, bernoulliMass p (z n)) * if W = (fun n _ => z n) then 1 else 0

/-- Pairwise randomization: all item-period cells are mutually independent. -/
noncomputable def prWeight (N T : ℕ) (p : ℝ) (W : Assignment N T) : ℝ :=
  ∏ n : Fin N, ∏ t : Fin T, bernoulliMass p (W n t)

/-- The marginal assignment probability required by Section 3. -/
structure Experiment (N T : ℕ) where
  p : ℝ
  p_pos : 0 < p
  p_lt_one : p < 1

/-- Expected total reward at one fixed assignment, over demand and other exogenous randomness. -/
noncomputable def expectedTotalReward {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (R : InventoryRun M Omega) (W : Assignment N T) : ℝ :=
  ∫ omega, totalReward R W omega ∂(R.P)

/-- The global treatment effect of Section 3. -/
noncomputable def gte {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (R : InventoryRun M Omega) : ℝ :=
  (expectedTotalReward R (globalAssignment N T true) -
    expectedTotalReward R (globalAssignment N T false)) / ((N : ℝ) * T)

/-- Expected Horvitz--Thompson/IPW estimator under an explicit assignment mass function. -/
noncomputable def expectedIPW {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (E : Experiment N T) (R : InventoryRun M Omega)
    (weight : Assignment N T → ℝ) : ℝ :=
  (∑ W : Assignment N T, weight W *
    ∑ n : Fin N, ∑ t : Fin T,
      (if W n t then (∫ omega, experimentalReward R W n t omega ∂(R.P)) / E.p
       else -(∫ omega, experimentalReward R W n t omega ∂(R.P)) / (1 - E.p))) /
    ((N : ℝ) * T)

/-- Design-specific IPW bias: expected estimator minus GTE. -/
noncomputable def designBias {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (E : Experiment N T) (R : InventoryRun M Omega)
    (weight : Assignment N T → ℝ) : ℝ := expectedIPW E R weight - gte R

/-- Conditional expectation over a finite assignment law, conditional on one cell. The exact SW,
IR and PR weights all have denominator `p` or `1-p`; `Experiment` makes both positive. -/
noncomputable def conditionalAssignmentExpectation {N T : ℕ} (E : Experiment N T)
    (weight : Assignment N T → ℝ) (n : Fin N) (t : Fin T) (w : Bool)
    (f : Assignment N T → ℝ) : ℝ :=
  (∑ W : Assignment N T, if W n t = w then weight W * f W else 0) /
    (if w then E.p else 1 - E.p)

end InventoryExperimentBias


