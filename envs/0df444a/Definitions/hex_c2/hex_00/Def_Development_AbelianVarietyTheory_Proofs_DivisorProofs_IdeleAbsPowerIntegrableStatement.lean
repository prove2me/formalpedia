-- Prove2me | Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:17.245385+00:00
-- url     : https://prove2.me/theorems/c20081ff-4d5d-5d84-bdee-df8897c19fd7
-- title:
--   Idele Abs Power Integrable Statement
-- statement:
--   Definitions and structural lemmas for Idele Abs Power Integrable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleAbsPowerIntegrableStatement.lean

import Mathlib
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrable
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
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


