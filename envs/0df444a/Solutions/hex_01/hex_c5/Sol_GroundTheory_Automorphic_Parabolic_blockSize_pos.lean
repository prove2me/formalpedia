-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.blockSize_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:03.077627+00:00
-- url     : https://prove2.me/submissions/04f44a65-06da-465a-afcd-a1ea33c86ea0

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
theorem _root_.solution (a : Set.range β) : 0 < blockSize β a := by
  obtain ⟨i, hi⟩ := a.2
  exact Fintype.card_pos_iff.2 ⟨⟨i, Subtype.ext hi⟩⟩
end GroundTheory.Automorphic.Parabolic
