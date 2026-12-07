-- Prove2me | Definitions.hex_30.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:50.856821+00:00
-- url     : https://prove2.me/theorems/306e1d25-1937-513e-8936-a023f7f18864
-- title:
--   Model Evaluation Preserves Admissible Statement
-- statement:
--   Definitions and structural lemmas for Model Evaluation Preserves Admissible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationPreservesAdmissibleStatement.lean

import Mathlib
import Definitions.hex_b2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissible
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


