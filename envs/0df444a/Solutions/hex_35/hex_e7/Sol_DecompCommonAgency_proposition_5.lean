-- Prove2me | solution 1 for DecompCommonAgency.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:18.015062+00:00
-- url     : https://prove2.me/submissions/56499204-b20a-4bc9-a298-bb1a68b0527f

import Mathlib
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution (D : DelegationModel) (i : Fin 2) (oi κ : ℝ)
    (htip : TypeIndependentPeaked D i oi)
    (hoi : oi ∈ D.outcomeSet i)
    (hkappa : IsKappa D (otherPrincipal i) κ) :
    (((∀ t ∈ Icc D.lower D.upper, t - oi ∈ D.outcomeSet (otherPrincipal i)) ∧
      RightContinuousOn (delegationMultiplier D κ oi (otherPrincipal i))
        (Ico D.lower D.upper) ∧
      MonotoneOn (delegationMultiplier D κ oi (otherPrincipal i))
        (Ico D.lower D.upper) ∧
      D.lower - oi = D.ideal (otherPrincipal i) D.lower ∧
      D.upper - oi - D.ideal (otherPrincipal i) D.upper ≤ 0) →
      IsDelegationInduced D
        (twoMenus i {oi} ((fun t => t - oi) '' Icc D.lower D.upper))) ∧
    (((∀ t ∈ Icc D.lower D.upper,
        D.ideal (otherPrincipal i) t ∈ D.outcomeSet (otherPrincipal i)) ∧
      IntervalIntegrable (fun s => D.ideal (otherPrincipal i) s) volume D.lower D.upper ∧
      (∀ t ∈ Icc D.lower D.upper,
        (t - oi) * D.ideal (otherPrincipal i) t -
            (D.ideal (otherPrincipal i) t) ^ 2 / 2 +
            (D.ideal (otherPrincipal i) D.lower) ^ 2 / 2 -
            (D.lower - oi) * D.ideal (otherPrincipal i) D.lower =
          ∫ s in D.lower..t, D.ideal (otherPrincipal i) s)) →
      IsDelegationInduced D
        (twoMenus i {oi}
          (D.ideal (otherPrincipal i) '' Icc D.lower D.upper))) := by
  letI := D.prior_probability
  have hu : D.upper ∈ Icc D.lower D.upper := ⟨D.lower_le_upper, le_rfl⟩
  have htop : D.prior (Iic D.upper) = 1 := le_antisymm prob_le_one <| by
    rw [← D.prior_supported]
    exact measure_mono Icc_subset_Iic_self
  have hm : IsLocalMax D.F D.upper := by
    apply Eventually.of_forall
    intro x
    change D.F x ≤ D.F D.upper
    rw [D.cdf_eq, D.cdf_eq, htop]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  exact ((D.density_pos _ hu).ne' (hm.hasDerivAt_eq_zero (D.density_deriv _ hu))).elim
