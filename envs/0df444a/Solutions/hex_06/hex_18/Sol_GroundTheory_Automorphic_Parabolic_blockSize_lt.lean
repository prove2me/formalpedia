-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.blockSize_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:58.750131+00:00
-- url     : https://prove2.me/submissions/9957a312-4982-4f3d-8418-74b1f8839bc2

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hβ : ∃ i j, β i ≠ β j) (a : Set.range β) : blockSize β a < n := by
  obtain ⟨i, j, hij⟩ := hβ
  have hout : ∃ k, blockOf β k ≠ a := by
    by_contra hall
    push Not at hall
    exact hij ((congrArg Subtype.val (hall i)).trans (congrArg Subtype.val (hall j)).symm)
  obtain ⟨k, hk⟩ := hout
  have := Fintype.card_subtype_lt (p := fun i => blockOf β i = a) hk
  rwa [Fintype.card_fin] at this
end GroundTheory.Automorphic.Parabolic
