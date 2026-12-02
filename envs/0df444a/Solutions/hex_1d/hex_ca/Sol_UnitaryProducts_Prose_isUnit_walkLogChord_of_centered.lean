-- Prove2me | solution 1 for UnitaryProducts.Prose.isUnit_walkLogChord_of_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:47.229047+00:00
-- url     : https://prove2.me/submissions/e4c11b2c-8ec5-44da-b288-03cf7b45e63d

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
public import Theorems.hex_03.hex_7f.Thm_UnitaryProducts_chord_ne_zero_of_slitPlane
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian)
    (hn : ‖H‖ < π) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + u • (evol H 1 - 1)) := by
  letI : IsStarNormal (evol H 1) := ⟨by
    change star (evol H 1) * evol H 1 = evol H 1 * star (evol H 1)
    rw [star_evol_mul_self hH 1, mul_eq_one_comm.mpr (star_evol_mul_self hH 1)]⟩
  rw [← cfc_unit_chord (evol H 1) u]
  apply isUnit_cfc (p := IsStarNormal) (fun z : ℂ ↦ 1 + u • (z - 1)) (evol H 1)
    (by fun_prop) inferInstance
  exact fun z hz ↦ chord_ne_zero_of_slitPlane (spectrum_evol_one_subset_slitPlane hH hn hz) hu
end UnitaryProducts.Prose
