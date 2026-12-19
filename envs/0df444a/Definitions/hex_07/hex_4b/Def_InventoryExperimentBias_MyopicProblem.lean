-- Prove2me | Definitions.hex_07.hex_4b.Def_InventoryExperimentBias_MyopicProblem
-- name    : InventoryExperimentBias_MyopicProblem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:27:58.748059+00:00
-- url     : https://prove2.me/theorems/074b54ef-f68e-5010-989e-0930f18c6c5a
-- title:
--   Problem (2) — constrained myopic inventory problem
-- statement:
--   The myopic problem maximizes the sum of expected positive-part rewards subject to item inventory lower bounds and the shared capacity. General demand laws carry genuine probability measures and integrable demand. The generalized inverse uses the source's convention, with the separate lower-support convention at probability zero; the newsvendor-target set at level $q$ is $\{x: F(x^-)\le q\le F(x)\}$, and the item maximizer sets of Proposition 1 are defined from it.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Problem (2), p. 5

import Definitions.hex_0f.hex_cb.Def_InventoryExperimentBias_System

open MeasureTheory
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- A general item demand law for Proposition 1. -/
structure DemandLaw where
  P : Measure ℝ
  probability : IsProbabilityMeasure P
  integrable_id : Integrable (fun x : ℝ => x) P

attribute [instance] DemandLaw.probability

/-- Distribution function of a demand law. -/
noncomputable def DemandLaw.cdf (D : DemandLaw) (x : ℝ) : ℝ := ENNReal.toReal (D.P (Set.Iic x))

/-- The generalized inverse convention printed in Proposition 1, including `q=0`. -/
noncomputable def DemandLaw.quantile (D : DemandLaw) (q : ℝ) : ℝ :=
  if q = 0 then sInf {x : ℝ | 0 < D.cdf x} else sInf {x : ℝ | q ≤ D.cdf x}

/-- The set of unconstrained newsvendor targets at critical level `q`: the points `x` with
`F(x) ≥ q` and `F(y) ≤ q` for every `y < x` (that is, `F(x⁻) ≤ q ≤ F(x)`). For `q ∈ (0,1)` this is
the closed interval from `F⁻¹(q) = inf {F ≥ q}` to `inf {F > q}`; it is the singleton `{F⁻¹(q)}`
exactly when `F` does not stay flat at level `q`, as for every continuous strictly increasing
CDF. It is empty when `q = 1` and the demand law has unbounded support. -/
def DemandLaw.newsvendorTargets (D : DemandLaw) (q : ℝ) : Set ℝ :=
  {x : ℝ | q ≤ D.cdf x ∧ ∀ y < x, D.cdf y ≤ q}

/-- The item-level Lagrangian maximizer set of Proposition 1 (corrected at flat CDF levels).
For `0 ≤ λ < m_n` it is the image of the newsvendor targets at `(m_n-λ)/M_n` under
`s ↦ max (I_n, s)`; this equals the printed singleton `{max (I_n, F⁻¹((m_n-λ)/M_n))}` whenever the
CDF is not flat at that level. For `λ = m_n` it is the printed interval
`[I_n, max (I_n, F⁻¹(0))]`, and for `λ > m_n` it is `{I_n}`. -/
noncomputable def lawMaximizers {N T : ℕ} (M : System N T) (I : Fin N → ℝ)
    (D : Fin N → DemandLaw) (lambda : ℝ) (n : Fin N) : Set ℝ :=
  if lambda < M.margin n then
    (fun x => max (I n) x) ''
      (D n).newsvendorTargets ((M.margin n - lambda) / M.totalMargin n)
  else if lambda = M.margin n then
    Set.Icc (I n) (max (I n) ((D n).quantile 0))
  else
    {I n}

/-- Item Lagrangian objective for the general demand distribution. -/
noncomputable def itemLagrangian {N T : ℕ} (M : System N T) (D : Fin N → DemandLaw)
    (lambda : ℝ) (n : Fin N) (s : ℝ) : ℝ :=
  (∫ d, M.positiveReward n s d ∂((D n).P)) - lambda * s

/-- Problem (2): expected positive reward subject to the inventory lower bounds and shared capacity. -/
structure MyopicProblem {N T : ℕ} (M : System N T) where
  openingInventory : Fin N → ℝ
  expectedPositiveReward : Fin N → ℝ → ℝ

/-- Problem (2) constructed from the genuine demand laws. -/
noncomputable def myopicFromLaws {N T : ℕ} (M : System N T) (I : Fin N → ℝ)
    (D : Fin N → DemandLaw) : MyopicProblem M where
  openingInventory := I
  expectedPositiveReward n s := ∫ d, M.positiveReward n s d ∂((D n).P)

/-- Feasibility in problem (2). -/
def MyopicProblem.Feasible {N T : ℕ} {M : System N T} (P : MyopicProblem M)
    (S : Fin N → ℝ) : Prop :=
  (∀ n, P.openingInventory n ≤ S n) ∧ (∑ n, S n) ≤ M.capacity

/-- A solution of the constrained myopic problem (2). -/
def MyopicProblem.IsOptimal {N T : ℕ} {M : System N T} (P : MyopicProblem M)
    (S : Fin N → ℝ) : Prop :=
  P.Feasible S ∧ ∀ S', P.Feasible S' →
    (∑ n, P.expectedPositiveReward n (S' n)) ≤
      ∑ n, P.expectedPositiveReward n (S n)

end InventoryExperimentBias


