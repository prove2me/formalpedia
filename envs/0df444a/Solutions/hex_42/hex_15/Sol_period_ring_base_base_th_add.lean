-- Prove2me | solution 1 for period_ring_base.base_th_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:24:50.813641+00:00
-- url     : https://prove2.me/submissions/6228c98f-0938-4671-ba31-e521694350c5

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Theorems.hex_69.hex_1f.Thm_period_ring_base_BaseB_th_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open BaseB
variable (l : ℕ) [Fact l.Prime]
namespace period_ring_base
theorem _root_.solution : ∀ x ∈ Plus l, ∀ y ∈ Plus l, th l (x + y) = th l x + th l y := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_add, th_alg, th_alg, th_alg, map_add]
end period_ring_base
