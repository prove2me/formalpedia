-- Prove2me | Definitions.hex_ba.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabilizerFixesVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabilizerFixesVacuum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:03:39.735515+00:00
-- url     : https://prove2.me/theorems/ba2425ff-43e0-57ce-8ffe-7da697d9d540
-- title:
--   Inert Place Lattice Stabilizer Fixes Vacuum
-- statement:
--   Definitions and structural lemmas for Inert Place Lattice Stabilizer Fixes Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceLatticeStabilizerFixesVacuum.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_d5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalAtFinitePlaceUnitaryGroupStatement
import Definitions.hex_bb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlaceStatement
import Definitions.hex_88.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceSchwartzBruhatVacuumConditionEqSmulStatement
import Definitions.hex_c7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumScalarEqOneInertPlaceStatement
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
end GlobalTheory.InertSph


