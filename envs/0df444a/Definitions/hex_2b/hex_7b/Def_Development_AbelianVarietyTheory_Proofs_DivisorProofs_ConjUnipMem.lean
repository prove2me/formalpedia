-- Prove2me | Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnipMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjUnipMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:32.620141+00:00
-- url     : https://prove2.me/theorems/2b7bb27a-ce81-52cc-ab7b-d2aa1818cae3
-- title:
--   Conj Unip Mem
-- statement:
--   Definitions and structural lemmas for Conj Unip Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjUnipMem.lean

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
namespace GlobalTheory.ThK.LevNorm
end GlobalTheory.ThK.LevNorm


