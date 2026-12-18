-- Prove2me | Definitions.hex_f5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenPartitionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenPartitionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T12:13:01.13187+00:00
-- url     : https://prove2.me/theorems/f5ffa49b-7ade-57a0-a84d-3e016bd232e4
-- title:
--   Config ALocal Eigen Partition Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Eigen Partition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenPartitionStatement.lean

import Mathlib
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenPartition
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


