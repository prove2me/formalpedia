-- Prove2me | solution 1 for UnitaryProducts.PaperProof.exists_norm_eq_unitSupNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:35:38.024157+00:00
-- url     : https://prove2.me/submissions/ad4fa201-a577-477a-a957-de1e49124a27

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hc : ContinuousOn F (Icc (0 : ℝ) 1)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖F s‖ = unitSupNorm F := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩) hc.norm
  refine ⟨s, hs, le_antisymm (norm_le_unitSupNorm hc hs) ?_⟩
  exact csSup_le ⟨‖F s‖, s, hs, rfl⟩ (by
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht)
end UnitaryProducts.PaperProof
