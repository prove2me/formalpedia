-- Prove2me | solution 1 for UnitaryProducts.Prose.bounded_walkLogResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:10.505503+00:00
-- url     : https://prove2.me/submissions/537787ff-f61f-43fc-9e58-e07bae96e097

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_80.hex_1a.Thm_UnitaryProducts_continuousOn_walkLogResolvent


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {V : ℝ → A} {S : Set ℝ} (hS : IsCompact S)
    (hV : ContinuousOn V S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ∃ C : ℝ, ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ‖walkLogResolvent (V s) u‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_walkLogResolvent hV hu)
  exact ⟨C, fun s hs u hu ↦ hC (s, u) ⟨hs, hu⟩⟩
end UnitaryProducts.Prose
