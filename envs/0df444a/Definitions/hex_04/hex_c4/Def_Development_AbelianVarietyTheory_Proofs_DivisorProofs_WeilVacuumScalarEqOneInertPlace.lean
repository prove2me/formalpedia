-- Prove2me | Definitions.hex_04.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumScalarEqOneInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumScalarEqOneInertPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:49.58434+00:00
-- url     : https://prove2.me/theorems/04c4d747-9db4-5d4c-a681-66b2df791e16
-- title:
--   Weil Vacuum Scalar Eq One Inert Place
-- statement:
--   Definitions and structural lemmas for Weil Vacuum Scalar Eq One Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilVacuumScalarEqOneInertPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceDoubledFirstFactorMemSiegelClosureStatement
import Definitions.hex_01.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesVacuumTensorSiegelParabolicInStatement
import Definitions.hex_a2.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesIntegralUnipotentInertPlaceStatement
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberFieldStatement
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
namespace GlobalTheory.InertScalar
end GlobalTheory.InertScalar
end


