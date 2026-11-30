-- Prove2me | solution 1 for lintegral_fin1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:21.252342+00:00
-- url     : https://prove2.me/submissions/768ed8da-846c-4a5f-9ccb-bce62ed64ab3

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution (F : (Fin 1 → ℝ) → ENNReal) :
    ∫⁻ v : (Fin 1 → ℝ), F v = ∫⁻ x : ℝ, F (fun _ ↦ x) := by
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding F).symm
