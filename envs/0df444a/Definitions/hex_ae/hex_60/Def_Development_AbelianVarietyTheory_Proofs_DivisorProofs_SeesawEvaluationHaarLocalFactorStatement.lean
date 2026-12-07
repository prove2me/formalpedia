-- Prove2me | Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLocalFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLocalFactorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:34:14.909455+00:00
-- url     : https://prove2.me/theorems/ae602ff8-5064-5700-b052-9b1fe86b63b1
-- title:
--   Seesaw Evaluation Haar Local Factor Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Evaluation Haar Local Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLocalFactorStatement.lean

import Mathlib
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLocalFactor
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
open scoped Classical


