-- Prove2me | solution 1 for GlobalTheory.Mem.SpectralModel.delp_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:21:23.159157+00:00
-- url     : https://prove2.me/submissions/3d386897-90fb-4f5e-b3d0-a2082ef828fb

import Mathlib
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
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
theorem _root_.solution {B : Base} {C : Cols B} {W : RowsRest B C} (S : SStage B C W) (h : 0 < W.Dall) : 0 ≤ W.delp := by
  have a : (W.Drows : ℝ) ≤ W.Dall := by exact_mod_cast rows_le_of S
  have b : (0 : ℝ) < W.Dall := by exact_mod_cast h
  rw [W.D_eq] at a
  nlinarith
end GlobalTheory.Mem.SpectralModel
