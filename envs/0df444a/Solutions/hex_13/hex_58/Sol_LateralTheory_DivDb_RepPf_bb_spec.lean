-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.bb_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:52:08.697057+00:00
-- url     : https://prove2.me/submissions/256177b7-a2bb-43e0-a009-7c8e33b0f84d

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_ef.hex_b8.Thm_LateralTheory_DivDb_RepPf_mem_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) (j : Fin n) :
    (blk E j).Nonempty ∧ E (bb E j) j ≠ 0 := by
  have hne : (blk E j).Nonempty := ⟨j, mem_blk.2 (by rw [hM.2.1 j]; exact hp.2 j)⟩
  refine ⟨hne, ?_⟩
  unfold bb
  rw [dif_pos hne]
  exact mem_blk.1 (Finset.min'_mem _ hne)
end LateralTheory.DivDb.RepPf
