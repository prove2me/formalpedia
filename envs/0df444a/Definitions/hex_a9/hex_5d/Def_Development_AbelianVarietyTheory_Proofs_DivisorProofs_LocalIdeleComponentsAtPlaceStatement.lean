-- Prove2me | Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleComponentsAtPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleComponentsAtPlaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:25:28.750534+00:00
-- url     : https://prove2.me/theorems/a95dc092-47ab-5c35-9051-2d16616de4a7
-- title:
--   Local Idele Components At Place Statement
-- statement:
--   Definitions and structural lemmas for Local Idele Components At Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdeleComponentsAtPlaceStatement.lean

import Mathlib
import Definitions.hex_46.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleComponentsAtPlace
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


