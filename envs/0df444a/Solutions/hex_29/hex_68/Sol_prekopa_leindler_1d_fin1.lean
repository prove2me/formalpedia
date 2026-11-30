-- Prove2me | solution 1 for prekopa_leindler_1d_fin1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:26.29436+00:00
-- url     : https://prove2.me/submissions/e73809ff-683e-47c9-a1f8-6cad0a88b69b

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Theorems.hex_a2.hex_0b.Thm_prekopa_leindler_1d
import Theorems.hex_2b.hex_81.Thm_lintegral_fin1
import Theorems.hex_58.hex_e7.Thm_append_measurable
import Theorems.hex_fb.hex_b4.Thm_P2M_append_measurable__47feaba506f9
import Theorems.hex_97.hex_fc.Thm_fix_measurable
attribute [local fun_prop] append_measurable
attribute [local fun_prop] append_measurable'
attribute [local fun_prop] fix_measurable

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution
    {θ : ℝ} {f g h : (Fin 1 → ℝ) → ENNReal} (hθfgh : PLConditions 1 θ f g h)
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh
  rw [lintegral_fin1 f, lintegral_fin1 g, lintegral_fin1 h]
  exact prekopa_leindler_1d
    ⟨hθ0, hθ1⟩
    (by fun_prop)
    (by fun_prop)
    (by fun_prop)
    (fun x y ↦ hfgh (fun _ ↦ x) (fun _ ↦ y))
