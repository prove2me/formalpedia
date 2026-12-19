-- Prove2me | solution 1 for DecompCommonAgency.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:11.980623+00:00
-- url     : https://prove2.me/submissions/49b09cae-969c-44e0-847d-ce9011523584

import Mathlib
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution (D : DelegationModel)
    (hfeasible : ∀ i t, t ∈ Icc D.lower D.upper → D.ideal i t ∈ D.outcomeSet i)
    (hsum : ∀ t ∈ Icc D.lower D.upper, D.ideal 0 t + D.ideal 1 t = t) :
    IsDelegationInduced D (fun i => D.ideal i '' Icc D.lower D.upper) := by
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
