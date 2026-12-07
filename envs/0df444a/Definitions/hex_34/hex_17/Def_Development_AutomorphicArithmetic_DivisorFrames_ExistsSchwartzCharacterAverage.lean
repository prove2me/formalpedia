-- Prove2me | Definitions.hex_34.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzCharacterAverage
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzCharacterAverage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:26.840479+00:00
-- url     : https://prove2.me/theorems/3417becb-b8a0-52d1-be71-8e5ef7581e9f
-- title:
--   Exists Schwartz Character Average
-- statement:
--   Definitions and structural lemmas for Exists Schwartz Character Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSchwartzCharacterAverage.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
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
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


