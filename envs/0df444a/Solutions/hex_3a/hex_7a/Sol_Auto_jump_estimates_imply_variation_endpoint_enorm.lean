-- Prove2me | solution 1 for Auto.jump_estimates_imply_variation_endpoint_enorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:06:10.621343+00:00
-- url     : https://prove2.me/submissions/b2d2da7e-757e-4dc6-86b5-33f8483a7f1b

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_50.hex_fb.Thm_Auto_jump_estimates_imply_variation_endpoint
public import Theorems.hex_bf.hex_04.Thm_Auto_real_jump_estimate_of_enorm

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*}
    [SeminormedAddCommGroup B] (a : ℕ → B) {D : ℝ} (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal D * ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / (2 : ℝ)))) :
    naturalVariationSeminorm a 2 ≤ ENNReal.ofReal √D := by
  exact jump_estimates_imply_variation_endpoint a hD
    (real_jump_estimate_of_enorm a hD hjump)
end Auto
