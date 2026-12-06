-- Prove2me | Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:15:04.991363+00:00
-- url     : https://prove2.me/theorems/04bc8d9c-ae03-50da-84a0-c10392bd7ef9
-- title:
--   Hyperbolic Decomp Continuous
-- statement:
--   Definitions and structural lemmas for Hyperbolic Decomp Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicDecompContinuous.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.LeviCont
end GlobalTheory.LeviCont


