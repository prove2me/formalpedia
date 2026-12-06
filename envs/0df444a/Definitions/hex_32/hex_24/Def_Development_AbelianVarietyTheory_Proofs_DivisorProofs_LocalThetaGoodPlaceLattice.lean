-- Prove2me | Definitions.hex_32.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:48:15.310863+00:00
-- url     : https://prove2.me/theorems/32240665-38cb-544a-8415-f71d0d520116
-- title:
--   Local Theta Good Place Lattice
-- statement:
--   Definitions and structural lemmas for Local Theta Good Place Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaGoodPlaceLattice.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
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
namespace GlobalTheory.LeviLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LeviLoc


