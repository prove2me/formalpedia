-- Prove2me | Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
-- name    : DecompCommonAgency_otherPrincipal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:08.501526+00:00
-- url     : https://prove2.me/theorems/ddb32237-4fb7-5776-a3e6-8d8fdcfb7fce
-- title:
--   Delegation model, ideal points, kappa, and regime menus
-- statement:
--   The quadratic delegation model, type-independent peakedness, ideal points, the attained constant `kappa`, and piecewise delegation menus.
-- source:
--   arXiv:2604.23971v1, Section 4, pp. 16--19 (PDF 18--21)

import Mathlib

/-! Section 4's quadratic delegation environment and its decomposition program. -/

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology

/-- The other principal in a two-principal model. -/
def otherPrincipal (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The primitives and standing assumptions of Section 4.  The outcome spaces are compact
subsets of `ℝ`, and the type prior has CDF `F` with continuous strictly positive density `density`.
-/
structure DelegationModel where
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  outcomeSet : Fin 2 → Set ℝ
  outcome_compact : ∀ i, IsCompact (outcomeSet i)
  outcome_nonempty : ∀ i, (outcomeSet i).Nonempty
  prior : Measure ℝ
  prior_probability : IsProbabilityMeasure prior
  prior_supported : prior (Set.Icc lower upper) = 1
  F : ℝ → ℝ
  density : ℝ → ℝ
  cdf_eq : ∀ t, F t = (prior (Set.Iic t)).toReal
  density_deriv : ∀ t ∈ Set.Icc lower upper, HasDerivAt F (density t) t
  density_continuous : ContinuousOn density (Set.Icc lower upper)
  density_pos : ∀ t ∈ Set.Icc lower upper, 0 < density t
  weight : Fin 2 → ℝ → ℝ
  weight_nonneg : ∀ i t, t ∈ Set.Icc lower upper → 0 ≤ weight i t
  ideal : Fin 2 → ℝ → ℝ

/-- Agent utility in the quadratic delegation model. -/
def delegationAgentUtility (o1 o2 t : ℝ) : ℝ := -(t - o1 - o2) ^ 2

/-- Principal `i`'s quadratic loss. -/
def delegationPrincipalUtility (D : DelegationModel) (i : Fin 2) (oi t : ℝ) : ℝ :=
  -D.weight i t * (oi - D.ideal i t) ^ 2

/-- A feasible direct mechanism for principal `i`. -/
def DelegationMechanism (D : DelegationModel) (i : Fin 2) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc D.lower D.upper, φ t ∈ D.outcomeSet i

/-- Range of a delegation mechanism on the type interval. -/
def delegationRange (D : DelegationModel) (φ : ℝ → ℝ) : Set ℝ :=
  φ '' Set.Icc D.lower D.upper

/-- A valid profile of delegation menus. -/
def IsDelegationMenuProfile (D : DelegationModel) (M : Fin 2 → Set ℝ) : Prop :=
  ∀ i, (M i).Nonempty ∧ M i ⊆ D.outcomeSet i

/-- The attained indirect utility against a fixed rival menu. -/
def IsDelegationIndirectValue (D : DelegationModel) (i : Fin 2)
    (rivalMenu : Set ℝ) (oi t value : ℝ) : Prop :=
  ∃ oj ∈ rivalMenu,
    delegationAgentUtility (if i = 0 then oi else oj) (if i = 0 then oj else oi) t = value ∧
    ∀ oj' ∈ rivalMenu,
      delegationAgentUtility (if i = 0 then oi else oj') (if i = 0 then oj' else oi) t ≤ value

/-- IC in the delegation decomposition program. -/
def DelegationIC (D : DelegationModel) (i : Fin 2) (rivalMenu : Set ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc D.lower D.upper, ∀ t' ∈ Set.Icc D.lower D.upper,
    ∃ vTruth vDeviation,
      IsDelegationIndirectValue D i rivalMenu (φ t) t vTruth ∧
      IsDelegationIndirectValue D i rivalMenu (φ t') t vDeviation ∧
      vDeviation ≤ vTruth

/-- Objective of the delegation decomposition program. -/
noncomputable def delegationValue (D : DelegationModel) (i : Fin 2) (φ : ℝ → ℝ) : ℝ :=
  ∫ t, delegationPrincipalUtility D i (φ t) t ∂D.prior

/-- A solution of the exact delegation `(P1-φ*_{-i})` problem. -/
def DelegationP1Optimal (D : DelegationModel) (i : Fin 2)
    (rivalMenu : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  DelegationMechanism D i φ ∧ DelegationIC D i rivalMenu φ ∧
  Integrable (fun t => delegationPrincipalUtility D i (φ t) t) D.prior ∧
  ∀ ψ : ℝ → ℝ, DelegationMechanism D i ψ → DelegationIC D i rivalMenu ψ →
    Integrable (fun t => delegationPrincipalUtility D i (ψ t) t) D.prior →
    delegationValue D i ψ ≤ delegationValue D i φ

/-- UPR in the quadratic model, written with the attained maximizer explicitly. -/
def DelegationUPR (D : DelegationModel) (φ : Fin 2 → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc D.lower D.upper, ∃ o1 o2,
    o1 ∈ delegationRange D (φ 0) ∧ o2 ∈ delegationRange D (φ 1) ∧
    (∀ x ∈ delegationRange D (φ 0), ∀ y ∈ delegationRange D (φ 1),
      delegationAgentUtility x y t ≤ delegationAgentUtility o1 o2 t) ∧
    delegationPrincipalUtility D 0 o1 t = delegationPrincipalUtility D 0 (φ 0 t) t ∧
    delegationPrincipalUtility D 1 o2 t = delegationPrincipalUtility D 1 (φ 1 t) t

/-- A `(P1-φ*_{-i})`-induced delegation menu profile. -/
def IsDelegationInduced (D : DelegationModel) (M : Fin 2 → Set ℝ) : Prop :=
  IsDelegationMenuProfile D M ∧
  ∃ φ : Fin 2 → ℝ → ℝ,
    DelegationP1Optimal D 0 (delegationRange D (φ 1)) (φ 0) ∧
    DelegationP1Optimal D 1 (delegationRange D (φ 0)) (φ 1) ∧
    DelegationUPR D φ ∧ ∀ i, M i = delegationRange D (φ i)

/-- Principal `i` has a type-independent ideal point. -/
def TypeIndependentPeaked (D : DelegationModel) (i : Fin 2) (oi : ℝ) : Prop :=
  ∀ t ∈ Set.Icc D.lower D.upper, D.ideal i t = oi

/-- `κ = min_t r_i(t)/2`, including attainment and the lower-bound property. -/
def IsKappa (D : DelegationModel) (i : Fin 2) (κ : ℝ) : Prop :=
  IsLeast ((fun t => D.weight i t / 2) '' Set.Icc D.lower D.upper) κ

/-- Right-continuity on an interval, with the paper's one-sided convention. -/
def RightContinuousOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ContinuousWithinAt f (S ∩ Set.Ici x) x

/-- The Lagrange-multiplier expression used in Propositions 5 and 7. -/
def delegationMultiplier (D : DelegationModel) (κ oi : ℝ) (j : Fin 2) (t : ℝ) : ℝ :=
  κ * D.F t + 2 * D.weight j t * (t - oi - D.ideal j t) * D.density t

/-- Menu profile with principal `i` offering `A` and the other principal offering `B`. -/
def twoMenus (i : Fin 2) (A B : Set ℝ) : Fin 2 → Set ℝ :=
  fun j => if j = i then A else B

/-- The piecewise-constant regime data in Proposition 7. -/
def IsRegimeData (D : DelegationModel) (K : ℕ)
    (cut : Fin (K + 2) → ℝ) (regime : Fin (K + 1) → ℝ) : Prop :=
  cut 0 = D.lower ∧ cut ⟨K + 1, by omega⟩ = D.upper ∧
  (∀ x : Fin (K + 1), cut x.castSucc < cut x.succ) ∧
  (∀ x, regime x ∈ D.outcomeSet 0) ∧
  ∀ x (t : ℝ),
    t ∈ (if x.val = K then Set.Icc (cut x.castSucc) (cut x.succ)
      else Set.Ico (cut x.castSucc) (cut x.succ)) →
    D.ideal 0 t = regime x ∧ t - regime x ∈ D.outcomeSet 1

/-- Principal 2's piecewise full-delegation menu in Proposition 7. -/
def piecewiseDelegationMenu (D : DelegationModel) (K : ℕ)
    (cut : Fin (K + 2) → ℝ) (regime : Fin (K + 1) → ℝ) : Set ℝ :=
  {o | ∃ x : Fin (K + 1), ∃ t,
    t ∈ (if x.val = K then Set.Icc (cut x.castSucc) (cut x.succ)
      else Set.Ico (cut x.castSucc) (cut x.succ)) ∧ o = t - regime x}

/-- The regime menu offered by principal 1. -/
def regimeMenu {K : ℕ} (regime : Fin (K + 1) → ℝ) : Set ℝ := Set.range regime

end DecompCommonAgency


