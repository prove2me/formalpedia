-- Prove2me | Definitions.hex_8a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussVacuumNondegenerateGaussianDualPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussVacuumNondegenerateGaussianDualPairStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:19.392484+00:00
-- url     : https://prove2.me/theorems/8a803b09-843b-5cf8-9d61-82de192e9269
-- title:
--   Exists Gauss Vacuum Nondegenerate Gaussian Dual Pair Statement
-- statement:
--   Definitions and structural lemmas for Exists Gauss Vacuum Nondegenerate Gaussian Dual Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaussVacuumNondegenerateGaussianDualPairStatement.lean

import Mathlib
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussVacuumNondegenerateGaussianDualPair
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
open scoped Classical


