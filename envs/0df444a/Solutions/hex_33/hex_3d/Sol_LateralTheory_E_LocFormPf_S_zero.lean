-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.S_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:44.636465+00:00
-- url     : https://prove2.me/submissions/690cf974-391b-4a87-8922-e03c6e6ac78a

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_1a.hex_13.Thm_LateralTheory_E_LocFormPf_sec_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) (V : Scheme.{0}) : S q i V 0 = 0 := sec_zero q i V
end LateralTheory.E.LocFormPf
