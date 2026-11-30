-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.rel_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:14.346334+00:00
-- url     : https://prove2.me/submissions/0a365d08-cd3f-4099-ae6c-680fc7851347

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_2a.hex_14.Thm_GlobalTheory_SBInvSpan_int_zero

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
variable {m p : Type} [Fintype m] [DecidableEq m]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution (t c : k) (X : Matrix m p k) : Rel t c X X :=
  ⟨0, 0, int_zero, int_zero, by simp⟩
end GlobalTheory.SBInvSpan
