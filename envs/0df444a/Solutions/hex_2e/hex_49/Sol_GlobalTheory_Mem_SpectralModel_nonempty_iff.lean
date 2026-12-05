-- Prove2me | solution 1 for GlobalTheory.Mem.SpectralModel.nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:48.586402+00:00
-- url     : https://prove2.me/submissions/6ab45ac6-9f57-4f07-ab61-67048bde20d3

import Mathlib
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Theorems.hex_11.hex_31.Thm_GlobalTheory_Mem_SpectralModel_exists_sStage
import Theorems.hex_14.hex_c8.Thm_GlobalTheory_Mem_SpectralModel_codeWords_of
import Theorems.hex_d7.hex_da.Thm_GlobalTheory_Mem_SpectralModel_colsPos_of
import Theorems.hex_7f.hex_78.Thm_GlobalTheory_Mem_SpectralModel_rows_le_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SpectralModel
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Loc NumberField IsDedekindDomain
namespace GlobalTheory.Mem.SpectralModel
theorem _root_.solution {B : Base} {C : Cols B} (W : RowsRest B C) :
    Nonempty (SStage B C W) ↔ CodeWords B.toPre ∧ ColsPos C ∧ W.Drows ≤ W.Dall := by
  refine ⟨fun ⟨S⟩ => ⟨codeWords_of S, colsPos_of S, rows_le_of S⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  obtain ⟨S, -⟩ := exists_sStage W h1 h2 h3 (fun _ => 1) (fun _ => one_pos) (fun _ => 0)
  exact ⟨S⟩
end GlobalTheory.Mem.SpectralModel
