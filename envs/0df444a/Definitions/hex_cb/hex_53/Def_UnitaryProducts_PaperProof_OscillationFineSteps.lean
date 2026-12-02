-- Prove2me | Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
-- name    : UnitaryProducts_PaperProof_OscillationFineSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:19:33.025402+00:00
-- url     : https://prove2.me/theorems/cb53decd-46d6-58ca-9e77-bf55f026473e
-- title:
--   Oscillation Fine Steps
-- statement:
--   Definitions and structural lemmas for Oscillation Fine Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def IsCheckpointPartition (n : ℕ) (s : ℕ → ℝ) : Prop :=
  Monotone s ∧ s 0 = 0 ∧ s n = 1
def HasMidpointOscillation (H : ℝ → 𝕄) (n : ℕ) (s : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
    ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ ε
def maxCellError (H : ℝ → 𝕄) (G : ℕ → 𝕄) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ⨆ j : Fin n, sSup (insert 0 ((fun x ↦ ‖H x - G j‖) '' Ioo (s j) (s (j + 1))))
end UnitaryProducts.PaperProof


