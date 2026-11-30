-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.int_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:04.883469+00:00
-- url     : https://prove2.me/submissions/71b0209c-00ce-4b2b-805a-12b526f8284a

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p q : Type}
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {a : k} (ha : a ∈ 𝒪[k]) {X : Matrix m p k} (hX : ∀ i j, X i j ∈ 𝒪[k]) :
    ∀ i j, (a • X) i j ∈ 𝒪[k] := fun i j => by simpa using mul_mem ha (hX i j)
end GlobalTheory.SBInvSpan
