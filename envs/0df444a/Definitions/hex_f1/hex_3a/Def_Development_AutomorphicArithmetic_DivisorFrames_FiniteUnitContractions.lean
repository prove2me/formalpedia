-- Prove2me | Definitions.hex_f1.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteUnitContractions
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FiniteUnitContractions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:37.454917+00:00
-- url     : https://prove2.me/theorems/f13a96f1-8acb-5f2e-a81f-b1d9cbf3e9a8
-- title:
--   Finite Unit Contractions
-- statement:
--   Definitions and structural lemmas for Finite Unit Contractions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteUnitContractions.lean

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


