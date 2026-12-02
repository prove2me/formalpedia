-- Prove2me | solution 1 for UnitaryProducts.PaperProof.maxCellError_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:55.613769+00:00
-- url     : https://prove2.me/submissions/69aa5ad3-fef0-4198-a176-f3a244da9c15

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
public import Theorems.hex_4a.hex_98.Thm_UnitaryProducts_PaperProof_checkpointPartition_pos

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
theorem _root_.solution {H : ℝ → 𝕄} {n : ℕ} {s : ℕ → ℝ}
    (hs : IsCheckpointPartition n s) (G : ℕ → 𝕄) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)), ‖H x - G j‖ ≤ ε) :
    maxCellError H G n s ≤ ε := by
  haveI : Nonempty (Fin n) := ⟨⟨0, checkpointPartition_pos hs⟩⟩
  refine ciSup_le fun j ↦ csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro z (rfl | ⟨x, hx, rfl⟩)
  · exact hε
  · exact hb j j.isLt x hx
end UnitaryProducts.PaperProof
