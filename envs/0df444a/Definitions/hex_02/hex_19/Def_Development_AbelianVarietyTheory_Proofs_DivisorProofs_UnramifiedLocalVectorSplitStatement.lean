-- Prove2me | Definitions.hex_02.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalVectorSplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalVectorSplitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:23:12.435627+00:00
-- url     : https://prove2.me/theorems/0219004b-a450-5d1d-8825-7c9176f16e62
-- title:
--   Unramified Local Vector Split Statement
-- statement:
--   Definitions and structural lemmas for Unramified Local Vector Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalVectorSplitStatement.lean

import Mathlib
import Definitions.hex_74.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalVectorSplit
import Mathlib
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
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


