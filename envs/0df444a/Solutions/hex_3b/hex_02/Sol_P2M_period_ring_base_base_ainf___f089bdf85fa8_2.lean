-- Prove2me | solution 2 for P2M_period_ring_base_base_ainf___f089bdf85fa8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:47.974384+00:00
-- url     : https://prove2.me/submissions/2a757bf1-1757-4d90-a6e6-a26b8e086a84

import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Definitions.hex_39.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_BaseAinfPlus
import Theorems.hex_8f.hex_07.Thm_P2M_period_ring_base_BaseC_ainf___1b57c9a1be74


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
namespace period_ring_base
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∀ x ∈ Ainf' l, φ l x ∈ Ainf' l :=
  BaseC.ainf_φ
end period_ring_base
