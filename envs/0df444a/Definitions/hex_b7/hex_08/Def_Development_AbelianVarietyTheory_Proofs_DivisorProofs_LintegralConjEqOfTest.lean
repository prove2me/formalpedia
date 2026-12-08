-- Prove2me | Definitions.hex_b7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfTest
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfTest
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T04:19:12.151379+00:00
-- url     : https://prove2.me/theorems/b7080dc5-42af-5534-bf04-849f95edd721
-- title:
--   Lintegral Conj Eq Of Test
-- statement:
--   Definitions and structural lemmas for Lintegral Conj Eq Of Test, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralConjEqOfTest.lean

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_5c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfWitness
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CoeConjEquivSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
namespace GlobalTheory.ResLine
def conjNormalEquiv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (b : G) (h : ∀ u, u ∈ N ↔ b * u * b⁻¹ ∈ N) : N ≃ₜ* N := GlobalTheory.ConjugationEquiv.conjEquiv N b h
end GlobalTheory.ResLine


