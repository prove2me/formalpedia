-- Prove2me | Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:44:04.925597+00:00
-- url     : https://prove2.me/theorems/51db0781-8944-55d7-8e65-c0633a5f2a95
-- title:
--   Skew Determinant Ne Zero First Space
-- statement:
--   Definitions and structural lemmas for Skew Determinant Ne Zero First Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewDeterminantNeZeroFirstSpace.lean

import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.SkewGram
end GlobalTheory.SkewGram


