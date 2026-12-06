-- Prove2me | Definitions.hex_fc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRankStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:16:27.656542+00:00
-- url     : https://prove2.me/theorems/fc4a3f86-b478-5f3e-a727-a3c09d5da4f5
-- title:
--   Small FConj Product Mem Full Rank Statement
-- statement:
--   Definitions and structural lemmas for Small FConj Product Mem Full Rank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallFConjProductMemFullRankStatement.lean

import Mathlib
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRank
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


