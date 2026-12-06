-- Prove2me | Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:49:07.021644+00:00
-- url     : https://prove2.me/theorems/21507786-01e5-544a-a55f-db5a0a307df9
-- title:
--   Rational Model Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Rational Model Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalModelCoordinatesStatement.lean

import Mathlib
import Definitions.hex_e8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinates
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)


