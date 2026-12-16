-- Prove2me | Definitions.hex_ae.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:10:05.649748+00:00
-- url     : https://prove2.me/theorems/ae008712-c80e-5cfb-a60e-465b27792a0a
-- title:
--   Seesaw Type BStabilizer Evaluation Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Type BStabilizer Evaluation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBStabilizerEvaluationStatement.lean

import Mathlib
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluation
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical nonZeroDivisors
open GlobalTheory.Doubling (absE)
open GlobalTheory.LocIdeal (locId)


