-- Prove2me | Definitions.hex_01.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesVacuumTensorSiegelParabolicInStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesVacuumTensorSiegelParabolicInStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:58.672388+00:00
-- url     : https://prove2.me/theorems/01e25fbe-c016-5bdd-9258-9276f38cedd9
-- title:
--   Doubled Weil Rep Fixes Vacuum Tensor Siegel Parabolic In Statement
-- statement:
--   Definitions and structural lemmas for Doubled Weil Rep Fixes Vacuum Tensor Siegel Parabolic In Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilRepFixesVacuumTensorSiegelParabolicInStatement.lean

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesVacuumTensorSiegelParabolicIn
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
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


