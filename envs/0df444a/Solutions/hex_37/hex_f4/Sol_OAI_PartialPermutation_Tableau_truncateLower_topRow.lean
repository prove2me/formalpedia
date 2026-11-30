-- Prove2me | solution 1 for OAI.PartialPermutation.Tableau.truncateLower_topRow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:19:36.467119+00:00
-- url     : https://prove2.me/submissions/c6cc33d5-79e6-4d8f-913c-71ee0e0848b0

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/PartialPermutation/Truncation.lean:L45-L58
-- (upload_full_project.md Phase 4): solution for node OAI.PartialPermutation.Tableau.truncateLower_topRow. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_f9.hex_4b.Def_PartialPermutation
import Definitions.hex_cd.hex_e2.Def_OAI_RepresentationTheory_PartialPermutation_SchurAverage
import Definitions.hex_91.hex_3a.Def_OAI_RepresentationTheory_PartialPermutation_ModuleTransport
import Definitions.hex_be.hex_43.Def_OAI_RepresentationTheory_PartialPermutation_Components
import Definitions.hex_d8.hex_7d.Def_OAI_RepresentationTheory_PartialPermutation_CentralKernels
import Definitions.hex_23.hex_eb.Def_OAI_RepresentationTheory_PartialPermutation_CompleteKernels
import Definitions.hex_2b.hex_d6.Def_OAI_RepresentationTheory_PartialPermutation_RegularRepresentation
import Definitions.hex_2a.hex_30.Def_OAI_RepresentationTheory_PartialPermutation_Plancherel
import Definitions.hex_1d.hex_d3.Def_OAI_RepresentationTheory_PartialPermutation_TrivialRepresentation
import Definitions.hex_dd.hex_22.Def_OAI_RepresentationTheory_PartialPermutation_ConvolutionKernels
import Definitions.hex_57.hex_91.Def_OAI_RepresentationTheory_PartialPermutation_ComponentGeometry
import Definitions.hex_03.hex_05.Def_OAI_RepresentationTheory_PartialPermutation_SmallKernels
import Definitions.hex_30.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_ProjectionCovers
import Definitions.hex_e9.hex_32.Def_OAI_RepresentationTheory_PartialPermutation_Restriction
import Definitions.hex_53.hex_a3.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicMatrices
import Definitions.hex_ec.hex_93.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicKernels
import Definitions.hex_93.hex_db.Def_OAI_RepresentationTheory_PartialPermutation_Equivalences
import Definitions.hex_7a.hex_2f.Def_OAI_RepresentationTheory_PartialPermutation_SymmetricTransfer
import Definitions.hex_c9.hex_3b.Def_OAI_RepresentationTheory_PartialPermutation_StandardTableaux
import Definitions.hex_e7.hex_1f.Def_OAI_RepresentationTheory_PartialPermutation_RankFillings
import Definitions.hex_68.hex_1a.Def_OAI_RepresentationTheory_PartialPermutation_DiagonalBounds
import Definitions.hex_40.hex_49.Def_OAI_RepresentationTheory_PartialPermutation_FillingExtensions
import Definitions.hex_a0.hex_c4.Def_OAI_RepresentationTheory_PartialPermutation_Interleavings
import Definitions.hex_2b.hex_6a.Def_OAI_RepresentationTheory_PartialPermutation_RowBounds
import Definitions.hex_e1.hex_ed.Def_OAI_RepresentationTheory_PartialPermutation_Truncation

-- ---- from OAI.RepresentationTheory.PartialPermutation.Truncation ----
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

lemma truncateLower_topRow (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ) :
    (truncateLower μ T b).rowLen 0 = μ.rowLen 0 := by
  have hm : ∀ j, (0,j) ∈ truncateLower μ T b ↔ (0,j) ∈ μ := by
    intro j
    rw [← YoungDiagram.mem_cells, mem_truncateLower]
    exact ⟨fun h => h.choose, fun h => ⟨h,fun hn => (hn rfl).elim⟩⟩
  apply le_antisymm
  · by_contra h
    have hh := (hm (μ.rowLen 0)).mp ((truncateLower μ T b).mem_iff_lt_rowLen.mpr (by omega))
    exact (lt_irrefl _) (μ.mem_iff_lt_rowLen.mp hh)
  · by_contra h
    have hh := (hm ((truncateLower μ T b).rowLen 0)).mpr (μ.mem_iff_lt_rowLen.mpr (by omega))
    exact (lt_irrefl _) ((truncateLower μ T b).mem_iff_lt_rowLen.mp hh)

end
end Tableau
end PartialPermutation
end

end OAI

-- ---- platform node ----
open OAI OAI.PartialPermutation OAI.PartialPermutation.Tableau
open Finset


theorem solution : type_of% @_root_.OAI.PartialPermutation.Tableau.truncateLower_topRow := @_root_.OAI.PartialPermutation.Tableau.truncateLower_topRow
