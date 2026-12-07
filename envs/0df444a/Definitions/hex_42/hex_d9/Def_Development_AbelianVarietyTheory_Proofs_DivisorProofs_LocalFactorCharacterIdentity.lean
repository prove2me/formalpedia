-- Prove2me | Definitions.hex_42.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:27.90649+00:00
-- url     : https://prove2.me/theorems/42d9c71c-a619-5d9d-aed4-5ce213884495
-- title:
--   Local Factor Character Identity
-- statement:
--   Definitions and structural lemmas for Local Factor Character Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorCharacterIdentity.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_b8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittCharacterConjugateInverse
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
noncomputable section
namespace GlobalTheory.ConeLawAChar
end GlobalTheory.ConeLawAChar
end


