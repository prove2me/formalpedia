-- Prove2me | Definitions.hex_16.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGoodPlaceIntertwinerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGoodPlaceIntertwinerStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:43:03.345008+00:00
-- url     : https://prove2.me/theorems/16665e4c-59a0-599b-8304-1f3f6481adf5
-- title:
--   Triple Local Good Place Intertwiner Statement
-- statement:
--   Definitions and structural lemmas for Triple Local Good Place Intertwiner Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGoodPlaceIntertwinerStatement.lean

import Mathlib
import Definitions.hex_12.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGoodPlaceIntertwiner
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


