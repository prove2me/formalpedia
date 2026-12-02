-- Prove2me | solution 1 for LateralTheory.E.FPColimPf.FPColim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:50:42.615142+00:00
-- url     : https://prove2.me/submissions/73073600-638e-47c3-a15c-cdba136fecc1

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
import Theorems.hex_70.hex_3b.Thm_LateralTheory_E_FPColimPf_colim_mkU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
namespace LateralTheory.E.FPColimPf
theorem _root_.solution : FPColim := by
  intro X S
  let _ : Algebra X S.right := S.hom.hom.toAlgebra
  exact ⟨Idx X S.right, inferInstance, inferInstance, colim_mkU S.right⟩
end LateralTheory.E.FPColimPf
