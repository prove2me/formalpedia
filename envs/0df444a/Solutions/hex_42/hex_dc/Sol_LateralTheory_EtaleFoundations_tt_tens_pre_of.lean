-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.tt_tens_pre_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:43.421135+00:00
-- url     : https://prove2.me/submissions/2a3cb17d-1704-493a-851c-a5a31d3bb3f6

import Definitions.hex_f2.hex_53.Def_Development_EtaleCohomology_TateTwists_TtTensExPf
import Definitions.hex_f2.hex_f7.Def_Development_EtaleCohomology_TateTwists_TtTensPrePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : tt_tens_pre := fun _ _ I J => ⟨TTP.tensPre I J⟩
end LateralTheory.EtaleFoundations
