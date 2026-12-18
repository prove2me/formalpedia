-- Prove2me | Definitions.hex_14.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestrictionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestrictionStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:25:23.581565+00:00
-- url     : https://prove2.me/theorems/149313c2-c4d7-557e-a2cd-793833a43961
-- title:
--   Adapted Evaluation Restriction Statement
-- statement:
--   Definitions and structural lemmas for Adapted Evaluation Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationRestrictionStatement.lean

import Mathlib
import Definitions.hex_00.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestriction
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


