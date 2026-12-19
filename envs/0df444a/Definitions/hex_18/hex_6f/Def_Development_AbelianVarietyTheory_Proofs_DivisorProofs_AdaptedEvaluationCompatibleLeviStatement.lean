-- Prove2me | Definitions.hex_18.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLeviStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLeviStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:51:42.803796+00:00
-- url     : https://prove2.me/theorems/186f36a7-b508-5211-af45-e1115e81a40e
-- title:
--   Adapted Evaluation Compatible Levi Statement
-- statement:
--   Definitions and structural lemmas for Adapted Evaluation Compatible Levi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationCompatibleLeviStatement.lean

import Mathlib
import Definitions.hex_c1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLevi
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


