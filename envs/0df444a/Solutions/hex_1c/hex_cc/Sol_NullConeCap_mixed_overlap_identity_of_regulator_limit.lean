-- Prove2me | solution 1 for NullConeCap.mixed_overlap_identity_of_regulator_limit
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:07:11.899116+00:00
-- url     : https://prove2.me/submissions/407e4f46-e41c-4d5e-91a0-e562ad702e7a

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem solution   {R ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Filter R} [F.NeBot]
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (mixed_defect : ∀ i, Tendsto (fun r =>
      ⟪regulated r i, direct r⟫_ℂ - ⟪regulated r i, regulated r i⟫_ℂ) F (𝓝 0)) :
    ∀ i, ⟪column i, ψ⟫_ℂ = ⟪column i, column i⟫_ℂ := by
  intro i
  have matchedLimit := ((column_limit i).inner (𝕜 := ℂ) direct_limit).sub
    ((column_limit i).inner (𝕜 := ℂ) (column_limit i))
  exact sub_eq_zero.mp (tendsto_nhds_unique matchedLimit (mixed_defect i))
