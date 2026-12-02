-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_sub_le_maxCellError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:58.128445+00:00
-- url     : https://prove2.me/submissions/141e5717-7508-4a7a-bdaa-c361711cb224

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
public import Theorems.hex_8c.hex_25.Thm_UnitaryProducts_PaperProof_cellError_bddAbove

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} (hreg : IsRegulated H 0 1)
    {n : ℕ} {s : ℕ → ℝ} (hs : IsCheckpointPartition n s) (G : ℕ → 𝕄)
    {j : ℕ} (hj : j < n) {x : ℝ} (hx : x ∈ Ioo (s j) (s (j + 1))) :
    ‖H x - G j‖ ≤ maxCellError H G n s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove ⟨j, hj⟩
    (le_csSup (cellError_bddAbove hreg hs G ⟨j, hj⟩) (Or.inr ⟨x, hx, rfl⟩))
end UnitaryProducts.PaperProof
