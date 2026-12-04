-- Prove2me | solution 1 for GlobalTheory.Mem.SpectralModel.low_end_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:21:26.866529+00:00
-- url     : https://prove2.me/submissions/23094d34-7125-4bff-973f-8089db7d81f9

import Mathlib
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional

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
theorem _root_.solution {B : Base} {C : Cols B} (W : RowsRest B C) (w : B.Word) (τ : Tau B.R) (l : ℕ)
    (h : l + 1 < B.R.k - 1) (hG : 2 ≤ (B.hcW w τ).v ⟨l, by omega⟩ - (B.hcW w τ).v ⟨l + 1, h⟩)
    (hu : (B.hcW w τ).u ⟨l + 1, by omega⟩ = (B.hcW w τ).v ⟨l + 1, h⟩ + 1 / 2) : IsEmpty (SStage B C W) := by
  refine ⟨fun S => ?_⟩
  have a := S.s.cloud_gap w τ l h
  have b := S.s.u_letter w τ l (by omega)
  have c := S.s.Del_pos
  rw [hu] at b
  split_ifs at b <;> linarith
end GlobalTheory.Mem.SpectralModel
