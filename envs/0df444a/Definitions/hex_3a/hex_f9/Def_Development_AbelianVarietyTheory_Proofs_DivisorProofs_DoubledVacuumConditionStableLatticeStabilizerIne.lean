-- Prove2me | Definitions.hex_3a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumConditionStableLatticeStabilizerIne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumConditionStableLatticeStabilizerIne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:10:08.185483+00:00
-- url     : https://prove2.me/theorems/3af9349c-3d84-5bac-88f3-3747340419e8
-- title:
--   Doubled Vacuum Condition Stable Lattice Stabilizer Ine
-- statement:
--   Definitions and structural lemmas for Doubled Vacuum Condition Stable Lattice Stabilizer Ine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumConditionStableLatticeStabilizerIne.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_1f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocal
import Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlace
import Definitions.hex_b7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilInertPlaceVacuumEigenfunction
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
namespace GlobalTheory.DblVacTransport
end GlobalTheory.DblVacTransport


