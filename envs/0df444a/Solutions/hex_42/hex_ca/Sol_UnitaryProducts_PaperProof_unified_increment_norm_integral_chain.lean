-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_increment_norm_integral_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:43.477476+00:00
-- url     : https://prove2.me/submissions/853fed0f-0008-4da8-a983-f67659eef6d9

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Theorems.hex_86.hex_1c.Thm_UnitaryProducts_PaperProof_unified_increment_eq_integral

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    ‖F b - F a‖ = ‖∫ s in a..b, derivWithin F J s‖ ∧
      ‖∫ s in a..b, derivWithin F J s‖ ≤
        ∫ s in a..b, ‖derivWithin F J s‖ := by
  exact ⟨congrArg norm (unified_increment_eq_integral hF ha hb hab),
    intervalIntegral.norm_integral_le_integral_norm hab⟩
end UnitaryProducts.PaperProof
