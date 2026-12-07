-- Prove2me | Definitions.hex_e2.hex_39.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalUnitsHaarComparison
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LocalUnitsHaarComparison
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:37:33.274094+00:00
-- url     : https://prove2.me/theorems/e239e8ad-1e8a-51ed-8d01-7386127de0e8
-- title:
--   Local Units Haar Comparison
-- statement:
--   Definitions and structural lemmas for Local Units Haar Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalUnitsHaarComparison.lean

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


