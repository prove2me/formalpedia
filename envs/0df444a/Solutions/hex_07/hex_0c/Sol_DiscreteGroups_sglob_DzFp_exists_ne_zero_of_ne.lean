-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.exists_ne_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:06:47.10014+00:00
-- url     : https://prove2.me/submissions/7e3b5c0a-0f63-45cb-97a5-ae789af15f16

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {l : Module.Dual ℂ V} (h0 : l ≠ 0) : ∃ v, l v ≠ 0 := by
  by_contra h
  push_neg at h
  exact h0 (LinearMap.ext h)
end DiscreteGroups.sglob.DzFp
