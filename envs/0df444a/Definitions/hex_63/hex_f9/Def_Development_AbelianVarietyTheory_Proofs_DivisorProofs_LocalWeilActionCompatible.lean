-- Prove2me | Definitions.hex_63.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:34:39.471482+00:00
-- url     : https://prove2.me/theorems/63f9582f-6f87-5b9c-a6b2-ce8158b318fa
-- title:
--   Local Weil Action Compatible
-- statement:
--   Definitions and structural lemmas for Local Weil Action Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilActionCompatible.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
end GlobalTheory.ThK.LemF
end


