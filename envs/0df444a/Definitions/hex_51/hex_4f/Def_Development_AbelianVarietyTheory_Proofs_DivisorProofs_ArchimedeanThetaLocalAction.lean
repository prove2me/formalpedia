-- Prove2me | Definitions.hex_51.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaLocalAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaLocalAction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:50:35.236911+00:00
-- url     : https://prove2.me/theorems/514fa3ad-da54-58ad-9aee-5b76a9d0a8e1
-- title:
--   Archimedean Theta Local Action
-- statement:
--   Definitions and structural lemmas for Archimedean Theta Local Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanThetaLocalAction.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_1f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSupportCompactInvarianceStatement
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartitionOfUnitySupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.ArchPure
open Matrix
variable {F : Type} [Field F] [NumberField F]
def mk (a : Ainf F) (b : Af F) : AF F := (a, b)
end GlobalTheory.ArchPure
namespace GlobalTheory.ArchPure
open Matrix
end GlobalTheory.ArchPure


