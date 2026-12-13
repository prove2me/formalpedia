-- Prove2me | solution 2 for Auto.aux_derivmul_aemeasurable_local
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:34.711988+00:00
-- url     : https://prove2.me/submissions/d490df0d-447b-490c-b514-ce22f9c761ee

module
public import Mathlib
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal
theorem solution {α β x y : ℝ} (hαβ : α < β)
    (hx : x ∈ Set.Icc α β) (hy : y ∈ Set.Icc α β) (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ 1 a (Set.Icc α β)) :
    AEMeasurable (fun t ↦ ‖t * deriv a t‖ₑ)
      ((aux_logarithmicMeasure α β).restrict (Set.Icc x y)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEMeasurable; try unfold deriv; try unfold aux_logarithmicMeasure; first | fun_prop | continuity | measurability | simp_all | aesop)
