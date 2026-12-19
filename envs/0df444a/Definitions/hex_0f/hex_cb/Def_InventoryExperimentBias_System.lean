-- Prove2me | Definitions.hex_0f.hex_cb.Def_InventoryExperimentBias_System
-- name    : InventoryExperimentBias_System
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:02.138209+00:00
-- url     : https://prove2.me/theorems/0fcbf264-9569-599a-9368-d3185a0c181e
-- title:
--   Section 2.1 — multi-item lost-sales inventory system
-- statement:
--   A positive finite item-by-period system has shared capacity, immediate replenishment, lost sales, zero opening inventory, the stated inventory transition, period reward, and terminal salvage. Prices, ordering costs, and holding costs satisfy the source sign conditions; $m_n$, $M_n$, $u_n$, $v_n$, and $R^+_{n,t}$ have their source definitions. Every expectation used later is backed by measurability and integrability.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Section 2.1, pp. 4-5

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace InventoryExperimentBias

universe u

/-- An item-by-period binary assignment matrix. Source indices start at one; `Fin` starts at zero. -/
abbrev Assignment (N T : ℕ) := Fin N → Fin T → Bool

/-- The constant all-control or all-treatment assignment. -/
def globalAssignment (N T : ℕ) (w : Bool) : Assignment N T := fun _ _ => w

/-- The finite-horizon economic primitives of Section 2.1. -/
structure System (N T : ℕ) where
  capacity : ℝ
  price : Fin N → ℝ
  orderCost : Fin N → ℝ
  holdingCost : Fin N → ℝ
  price_gt_cost : ∀ n, orderCost n < price n
  orderCost_nonneg : ∀ n, 0 ≤ orderCost n
  holdingCost_nonneg : ∀ n, 0 ≤ holdingCost n

namespace System

variable {N T : ℕ}

/-- `m_n=b_n-c_n`. -/
def margin (M : System N T) (n : Fin N) : ℝ := M.price n - M.orderCost n

/-- `M_n=b_n-c_n+h_n`. -/
def totalMargin (M : System N T) (n : Fin N) : ℝ :=
  M.price n - M.orderCost n + M.holdingCost n

/-- `u_n=m_n/M_n`. -/
noncomputable def criticalRatio (M : System N T) (n : Fin N) : ℝ := M.margin n / M.totalMargin n

/-- `v_n=1/M_n`. -/
noncomputable def inverseTotalMargin (M : System N T) (n : Fin N) : ℝ := (M.totalMargin n)⁻¹

/-- The positive-part reward `R⁺_{n,t}(s,d)=m_n s-M_n(s-d)⁺`. -/
def positiveReward (M : System N T) (n : Fin N) (s d : ℝ) : ℝ :=
  M.margin n * s - M.totalMargin n * max (s - d) 0

end System

/-- A demand-driven inventory path for every experimental assignment. Inventory is indexed by
natural time so that both the opening state `I_t` and terminal state `I_T` are available. -/
structure InventoryRun {N T : ℕ} (M : System N T) (Omega : Type u)
    [MeasurableSpace Omega] where
  P : Measure Omega
  probability : IsProbabilityMeasure P
  demand : Fin N → Fin T → Omega → ℝ
  orderUpTo : Assignment N T → Fin N → Fin T → Omega → ℝ
  inventory : Assignment N T → Fin N → ℕ → Omega → ℝ

attribute [instance] InventoryRun.probability

/-- The period reward, before terminal salvage. -/
def periodReward {N T : ℕ} {M : System N T} {Omega : Type u} [MeasurableSpace Omega]
    (R : InventoryRun M Omega) (W : Assignment N T) (n : Fin N) (t : Fin T)
    (omega : Omega) : ℝ :=
  M.price n * min (R.orderUpTo W n t omega) (R.demand n t omega) -
    M.orderCost n * (R.orderUpTo W n t omega - R.inventory W n t.val omega) -
    M.holdingCost n * max (R.orderUpTo W n t omega - R.demand n t omega) 0

/-- The observed item-period reward used by the experiment. In the last period it includes the
terminal salvage `c_n I_{n,T+1}`, exactly as stipulated in Section 2.1. -/
def experimentalReward {N T : ℕ} {M : System N T} {Omega : Type u} [MeasurableSpace Omega]
    (R : InventoryRun M Omega) (W : Assignment N T) (n : Fin N) (t : Fin T)
    (omega : Omega) : ℝ :=
  periodReward R W n t omega +
    if t.val + 1 = T then M.orderCost n * R.inventory W n T omega else 0

/-- Total reward including the terminal salvage `c_n I_{n,T+1}` (source time), represented
at Lean time `T` because source period one is Lean period zero. -/
def totalReward {N T : ℕ} {M : System N T} {Omega : Type u} [MeasurableSpace Omega]
    (R : InventoryRun M Omega) (W : Assignment N T) (omega : Omega) : ℝ :=
  (∑ n : Fin N, ∑ t : Fin T, periodReward R W n t omega) +
    ∑ n : Fin N, M.orderCost n * R.inventory W n T omega

/-- The exact feasibility, zero-initial-inventory, lost-sales dynamics and integrability
conditions of the Section 2 model. -/
structure IsInventoryRun {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] (R : InventoryRun M Omega) : Prop where
  demand_measurable : ∀ n t, Measurable (R.demand n t)
  orderUpTo_measurable : ∀ W n t, Measurable (R.orderUpTo W n t)
  inventory_measurable : ∀ W n t, Measurable (R.inventory W n t)
  demand_integrable : ∀ n t, Integrable (R.demand n t) R.P
  reward_integrable : ∀ W n t, Integrable (periodReward R W n t) R.P
  terminal_integrable : ∀ W n, Integrable (R.inventory W n T) R.P
  initial_zero : ∀ W n omega, R.inventory W n 0 omega = 0
  orderUpTo_ge_inventory : ∀ W n t omega,
    R.inventory W n t.val omega ≤ R.orderUpTo W n t omega
  capacity_feasible : ∀ W t omega, (∑ n : Fin N, R.orderUpTo W n t omega) ≤ M.capacity
  lost_sales_transition : ∀ W n t omega,
    R.inventory W n (t.val + 1) omega =
      max (R.orderUpTo W n t omega - R.demand n t omega) 0

/-- The uniform law on `[mu-alpha,mu+alpha]`, normalized when `alpha>0`. -/
noncomputable def uniformMeasure (mu alpha : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * alpha))⁻¹ •
    (volume.restrict (Set.Icc (mu - alpha) (mu + alpha)))

/-- A measurable random variable has the specified uniform law. -/
def HasUniformLaw {Omega : Type u} [MeasurableSpace Omega] (P : Measure Omega)
    (X : Omega → ℝ) (mu alpha : ℝ) : Prop :=
  Measurable X ∧ Measure.map X P = uniformMeasure mu alpha

end InventoryExperimentBias


