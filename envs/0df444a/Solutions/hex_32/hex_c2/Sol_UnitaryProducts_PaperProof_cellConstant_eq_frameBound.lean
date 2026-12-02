-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cellConstant_eq_frameBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:30:05.832199+00:00
-- url     : https://prove2.me/submissions/70b8cfcb-0ed9-43fc-ab37-311617bfd9ed

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_eb.hex_29.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameMult
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    cellConstant w = frameBound w - frameBound (w / 2) / 2 := by
  have habs : |w| < 2 * π := by rwa [abs_of_nonneg hw0]
  have hhalf0 : 0 ≤ w / 2 := div_nonneg hw0 (by norm_num)
  have hhalf : |w / 2| < 2 * π := by
    rw [abs_of_nonneg hhalf0]
    linarith [pi_pos]
  rw [cellConstant_eq_frameMult habs, ← frameBound_abs_eq_frameMult habs,
    ← frameBound_abs_eq_frameMult hhalf, abs_of_nonneg hw0, abs_of_nonneg hhalf0]
end UnitaryProducts.PaperProof
