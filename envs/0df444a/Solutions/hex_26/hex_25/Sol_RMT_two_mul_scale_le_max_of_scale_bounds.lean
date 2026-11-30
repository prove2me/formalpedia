-- Prove2me | solution 1 for RMT.two_mul_scale_le_max_of_scale_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:32.742025+00:00
-- url     : https://prove2.me/submissions/a41cfc55-5958-41a9-8d57-82f7b69fa92d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {D C k0 X Y : ℝ}
    (hD_nonneg : 0 ≤ D) (hC_nonneg : 0 ≤ C) (hk0_pos : 0 < k0)
    (hX_nonneg : 0 ≤ X) (hY_nonneg : 0 ≤ Y) (hY_le : Y ≤ X / k0)
    (hC_D : 4 * D ≤ C) (hCk0 : 1 ≤ C * k0) (hC_sq : 4 * D ≤ C ^ 2 * k0) :
    2 * D * X + 2 * D * Y * X ≤ max (C * X) ((C * X) ^ 2) := by
  by_cases hcase : C * X ≤ 1
  · have hCX_nonneg : 0 ≤ C * X := mul_nonneg hC_nonneg hX_nonneg
    have hmax : max (C * X) ((C * X) ^ 2) = C * X := by
      exact max_eq_left (by nlinarith [hCX_nonneg, hcase])
    have hk0Y_le_X : k0 * Y ≤ X := by
      calc
        k0 * Y = Y * k0 := by ring
        _ ≤ X := (le_div_iff₀ hk0_pos).mp hY_le
    have hCk0Y_le_CX : C * k0 * Y ≤ C * X := by
      calc
        C * k0 * Y = C * (k0 * Y) := by ring
        _ ≤ C * X := mul_le_mul_of_nonneg_left hk0Y_le_X hC_nonneg
    have hY_le_one : Y ≤ 1 := by
      calc
        Y ≤ (C * k0) * Y := by
          exact le_mul_of_one_le_left hY_nonneg hCk0
        _ = C * k0 * Y := by ring
        _ ≤ C * X := hCk0Y_le_CX
        _ ≤ 1 := hcase
    rw [hmax]
    have hterm : 2 * D * Y * X ≤ 2 * D * X := by
      have hcoef : 0 ≤ 2 * D * X := by positivity
      calc
        2 * D * Y * X = (2 * D * X) * Y := by ring
        _ ≤ (2 * D * X) * 1 := mul_le_mul_of_nonneg_left hY_le_one hcoef
        _ = 2 * D * X := by ring
    calc
      2 * D * X + 2 * D * Y * X
          ≤ 2 * D * X + 2 * D * X := add_le_add (le_refl (2 * D * X)) hterm
      _ = 4 * D * X := by ring
      _ ≤ C * X := mul_le_mul_of_nonneg_right hC_D hX_nonneg
  · have hcase' : 1 ≤ C * X := le_of_not_ge hcase
    have hCX_nonneg : 0 ≤ C * X := by linarith
    have hmax : max (C * X) ((C * X) ^ 2) = (C * X) ^ 2 := by
      exact max_eq_right (by nlinarith [hCX_nonneg, hcase'])
    rw [hmax]
    have hX_le_CX2 : X ≤ C * X ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcase' hX_nonneg
      simpa [mul_assoc, pow_two] using hmul
    have hfirst : 2 * D * X ≤ (C ^ 2 / 2) * X ^ 2 := by
      calc
        2 * D * X ≤ 2 * D * (C * X ^ 2) :=
          mul_le_mul_of_nonneg_left hX_le_CX2 (mul_nonneg (by positivity) hD_nonneg)
        _ = (2 * D * C) * X ^ 2 := by ring
        _ ≤ (C ^ 2 / 2) * X ^ 2 := by
          have hcoef : 2 * D * C ≤ C ^ 2 / 2 := by
            nlinarith [hC_D, hC_nonneg]
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg X)
    have hYmul_le : Y * X ≤ (X / k0) * X :=
      mul_le_mul_of_nonneg_right hY_le hX_nonneg
    have hcoef_second : 2 * D / k0 ≤ C ^ 2 / 2 := by
      rw [div_le_iff₀ hk0_pos]
      nlinarith [hC_sq]
    have hsecond : 2 * D * Y * X ≤ (C ^ 2 / 2) * X ^ 2 := by
      calc
        2 * D * Y * X = 2 * D * (Y * X) := by ring
        _ ≤ 2 * D * ((X / k0) * X) :=
          mul_le_mul_of_nonneg_left hYmul_le (mul_nonneg (by positivity) hD_nonneg)
        _ = (2 * D / k0) * X ^ 2 := by
          field_simp [hk0_pos.ne']
        _ ≤ (C ^ 2 / 2) * X ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef_second (sq_nonneg X)
    calc
      2 * D * X + 2 * D * Y * X
          ≤ (C ^ 2 / 2) * X ^ 2 + (C ^ 2 / 2) * X ^ 2 :=
            add_le_add hfirst hsecond
      _ = (C * X) ^ 2 := by ring
end RMT
