-- Prove2me | solution 1 for LateralTheory.E.ContIndPf.lsup_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:36.079709+00:00
-- url     : https://prove2.me/submissions/26723447-31cb-4ee9-b4c2-528638587b22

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
namespace LateralTheory.E.ContIndPf
theorem _root_.solution : lsup ([] : List X.Opens) = ⊥ := rfl
end LateralTheory.E.ContIndPf
