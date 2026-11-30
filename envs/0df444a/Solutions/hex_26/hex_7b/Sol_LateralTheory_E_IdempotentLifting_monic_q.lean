-- Prove2me | solution 1 for LateralTheory.E.IdempotentLifting.monic_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:57.291782+00:00
-- url     : https://prove2.me/submissions/1327b9b1-9c89-41d5-a868-52c6b6c11b22

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_89.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_IdemLiftOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.IdempotentLifting
namespace LateralTheory.E.IdempotentLifting
theorem _root_.solution : (X ^ 2 - X : ℤ[X]).Monic := by
  apply Polynomial.monic_X_pow_sub
  rw [degree_X]; decide
end LateralTheory.E.IdempotentLifting
