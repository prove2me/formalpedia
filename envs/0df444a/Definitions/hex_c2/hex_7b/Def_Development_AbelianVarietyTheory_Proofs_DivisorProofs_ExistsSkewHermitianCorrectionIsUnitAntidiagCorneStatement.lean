-- Prove2me | Definitions.hex_c2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewHermitianCorrectionIsUnitAntidiagCorneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewHermitianCorrectionIsUnitAntidiagCorneStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:43:34.712076+00:00
-- url     : https://prove2.me/theorems/c27b3106-4433-5647-868e-076ef234a431
-- title:
--   Exists Skew Hermitian Correction Is Unit Antidiag Corne Statement
-- statement:
--   Definitions and structural lemmas for Exists Skew Hermitian Correction Is Unit Antidiag Corne Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewHermitianCorrectionIsUnitAntidiagCorneStatement.lean

import Mathlib
import Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewHermitianCorrectionIsUnitAntidiagCorne
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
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


