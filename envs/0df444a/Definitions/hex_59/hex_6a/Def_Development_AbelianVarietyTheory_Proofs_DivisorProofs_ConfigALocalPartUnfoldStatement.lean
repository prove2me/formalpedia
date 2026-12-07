-- Prove2me | Definitions.hex_59.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartUnfoldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartUnfoldStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:51.598106+00:00
-- url     : https://prove2.me/theorems/596a90c2-54e2-5713-863f-7009351ffc68
-- title:
--   Config ALocal Part Unfold Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Part Unfold Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartUnfoldStatement.lean

import Mathlib
import Definitions.hex_ce.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartUnfold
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)


