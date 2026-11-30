-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.sum_blockSize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:46.411452+00:00
-- url     : https://prove2.me/submissions/9157c5e5-92da-40da-9ba1-27e7b67e558f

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
theorem _root_.solution : ∑ a : Set.range β, blockSize β a = n := by
  rw [show ∑ a : Set.range β, blockSize β a = Fintype.card (Σ a : Set.range β, Fiber β a) from
    (Fintype.card_sigma).symm]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (blockOf β)), Fintype.card_fin]
end GroundTheory.Automorphic.Parabolic
