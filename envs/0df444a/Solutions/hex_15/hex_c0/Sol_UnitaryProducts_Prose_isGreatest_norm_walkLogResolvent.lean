-- Prove2me | solution 1 for UnitaryProducts.Prose.isGreatest_norm_walkLogResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:31.745771+00:00
-- url     : https://prove2.me/submissions/82394e6a-702d-43c5-854f-76625432c03c

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
public import Theorems.hex_03.hex_7f.Thm_UnitaryProducts_chord_ne_zero_of_slitPlane


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (V : 𝕄) [IsStarNormal V]
    (hV : spectrum ℂ V ⊆ Complex.slitPlane) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun z : ℂ ↦ ‖(1 + u • (z - 1))⁻¹‖) '' spectrum ℂ V)
      ‖walkLogResolvent V u‖ := by
  have hn : ∀ z ∈ spectrum ℂ V, 1 + u • (z - 1) ≠ 0 :=
    fun z hz ↦ chord_ne_zero_of_slitPlane (hV hz) hu
  have he : cfc (fun z : ℂ ↦ (1 + u • (z - 1))⁻¹) V = walkLogResolvent V u := by
    rw [cfc_inv (p := IsStarNormal) (fun z : ℂ ↦ 1 + u • (z - 1)) V hn
      (by fun_prop) inferInstance, cfc_unit_chord]
    rfl
  rw [← he]
  exact IsGreatest.norm_cfc (p := IsStarNormal) _ V
    ((by fun_prop : ContinuousOn (fun z : ℂ ↦ 1 + u • (z - 1))
      (spectrum ℂ V)).inv₀ hn) inferInstance
end UnitaryProducts.Prose
