-- Prove2me | Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationIntertwinesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationIntertwinesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:40.238754+00:00
-- url     : https://prove2.me/theorems/271c05a5-7d40-521c-b57f-3a8c68709994
-- title:
--   Model Evaluation Intertwines Statement
-- statement:
--   Definitions and structural lemmas for Model Evaluation Intertwines Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationIntertwinesStatement.lean

import Mathlib
import Definitions.hex_9b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationIntertwines
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal


