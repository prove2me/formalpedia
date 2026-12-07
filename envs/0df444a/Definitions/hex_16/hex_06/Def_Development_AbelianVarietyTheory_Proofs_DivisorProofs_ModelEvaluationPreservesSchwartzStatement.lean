-- Prove2me | Definitions.hex_16.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesSchwartzStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesSchwartzStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:09:39.512316+00:00
-- url     : https://prove2.me/theorems/160655bd-e5f8-558c-959c-5c4f3fae1717
-- title:
--   Model Evaluation Preserves Schwartz Statement
-- statement:
--   Definitions and structural lemmas for Model Evaluation Preserves Schwartz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationPreservesSchwartzStatement.lean

import Mathlib
import Definitions.hex_18.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesSchwartz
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


