-- Prove2me | Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsStagesWithDelta
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsStagesWithDelta
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:59:48.7098+00:00
-- url     : https://prove2.me/theorems/05286bbb-3e32-5170-98d9-aab749e93d15
-- title:
--   Exists Stages With Delta
-- statement:
--   Definitions and structural lemmas for Exists Stages With Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsStagesWithDelta.lean

import Mathlib
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.EX GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
namespace GlobalTheory.StandInStages
def reweight {B : Base} {C : Cols B} (W : RowsRest B C) (kb : ∀ j, Tau B.R → Fin (B.R.sigW j).1 → ℤ)
    (ks : ∀ j, Tau B.R → Fin (B.R.sigW j).2 → ℤ) : RowsRest B C :=
  { W with kaBig := kb, kaSmall := ks, Ij := fun _ _ _ => 0, jw := fun _ _ _ => 0 }
def retol {B : Base} {C : Cols B} {W : RowsRest B C} (V : DivStage B C W) (η : ℝ) : DivStage B C W :=
  { V with div := { V.div with etaF := η } }
end GlobalTheory.StandInStages
end


