-- Prove2me | Definitions.hex_34.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairLocalZetaMatchNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairLocalZetaMatchNeZeroStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:57.996124+00:00
-- url     : https://prove2.me/theorems/3406963d-c0bc-5bfc-937f-66588096f6eb
-- title:
--   Standard Pair Local Zeta Match Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Standard Pair Local Zeta Match Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZeroStatement.lean

import Mathlib
import Definitions.hex_0b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairLocalZetaMatchNeZero
import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


