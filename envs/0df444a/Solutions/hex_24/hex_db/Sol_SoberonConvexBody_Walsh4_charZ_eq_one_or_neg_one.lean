-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.charZ_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:54:52.483807+00:00
-- url     : https://prove2.me/submissions/68c598ea-d9b1-46da-b5b5-162286635e5b

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution :
    ∀ I : Index, ∀ s : Pattern, charZ I s = 1 ∨ charZ I s = -1 := by
  decide
end SoberonConvexBody.Walsh4
