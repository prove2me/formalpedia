-- Prove2me | Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:51:28.202986+00:00
-- url     : https://prove2.me/theorems/566a8b83-c51b-59f3-8a8a-6c427bf2e84b
-- title:
--   Eigen Eq One
-- statement:
--   Definitions and structural lemmas for Eigen Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EigenEqOne.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzTensorNeZeroStatement
import Definitions.hex_ef.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMemStatement
import Definitions.hex_dc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizerStatement
import Definitions.hex_8c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMemStatement
import Definitions.hex_b5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledWeilSplitPlaceVacuumEigenfunctionStatement
import Definitions.hex_19.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledVacuumEigenvalueEqOneSplitPlaceStatement
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledStabilizerGeneratedDiagAntidiagSplitPlaceStatement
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
namespace GlobalTheory.SplitVac
end GlobalTheory.SplitVac


