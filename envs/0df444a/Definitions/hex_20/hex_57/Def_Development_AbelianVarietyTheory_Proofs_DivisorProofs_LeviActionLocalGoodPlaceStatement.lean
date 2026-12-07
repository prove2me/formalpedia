-- Prove2me | Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:32.059299+00:00
-- url     : https://prove2.me/theorems/2057bfdd-13f1-547b-ace5-5db6a104920c
-- title:
--   Levi Action Local Good Place Statement
-- statement:
--   Definitions and structural lemmas for Levi Action Local Good Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviActionLocalGoodPlaceStatement.lean

import Mathlib
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlace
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


