-- Prove2me | Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:30:08.515816+00:00
-- url     : https://prove2.me/theorems/f9edccc9-5d1f-5bee-bfe9-5b22d1769bae
-- title:
--   Darboux Adapted Plane Evaluation Statement
-- statement:
--   Definitions and structural lemmas for Darboux Adapted Plane Evaluation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxAdaptedPlaneEvaluationStatement.lean

import Mathlib
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv


