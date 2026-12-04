-- Prove2me | Definitions.hex_1a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:40:09.340712+00:00
-- url     : https://prove2.me/theorems/1ad52cd6-8f9b-50f8-aa14-5e65c1e3945e
-- title:
--   Hermitian Block Decomposition Hyperbolic
-- statement:
--   Definitions and structural lemmas for Hermitian Block Decomposition Hyperbolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBlockDecompositionHyperbolic.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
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
namespace GlobalTheory
end GlobalTheory


