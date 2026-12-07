-- Prove2me | solution 3 for LateralTheory.E.ContIndPf.lsup_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:39.087331+00:00
-- url     : https://prove2.me/submissions/cab2a2a0-2675-413b-ad75-ae926107519a

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}
theorem solution : lsup ([] : List X.Opens) = ⊥ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
