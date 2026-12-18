-- Prove2me | Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizerStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:19:57.619019+00:00
-- url     : https://prove2.me/theorems/de8921bb-c986-55b3-9b5b-b187a2cc8d76
-- title:
--   Config ALocal Eigen Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Eigen Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenStabilizerStatement.lean

import Mathlib
import Definitions.hex_f9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizer
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)


