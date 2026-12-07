-- Prove2me | Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:54.062816+00:00
-- url     : https://prove2.me/theorems/96967ef5-e97f-5502-ae5f-6ccf24f79cdc
-- title:
--   Unitary Stabilizer Preserves Vacuum Condition At Place
-- statement:
--   Definitions and structural lemmas for Unitary Stabilizer Preserves Vacuum Condition At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryStabilizerPreservesVacuumConditionAtPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_48.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertSph
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
end GlobalTheory.InertSph
namespace GlobalTheory.InertSph
end GlobalTheory.InertSph


