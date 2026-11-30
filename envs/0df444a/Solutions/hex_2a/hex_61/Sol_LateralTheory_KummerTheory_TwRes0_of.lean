-- Prove2me | solution 1 for LateralTheory.KummerTheory.TwRes0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:25.50799+00:00
-- url     : https://prove2.me/submissions/0c48ecfe-6139-42dd-a40e-7edaf56f1def

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_b1.hex_45.Def_Development_EtaleCohomology_KummerTheory_PrimIsPrimitiveRoot
import Theorems.hex_5e.hex_e1.Thm_LateralTheory_KummerTheory_twGen_res
import Theorems.hex_d2.hex_3c.Thm_LateralTheory_KummerTheory_twGen_zero_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : TwRes0 := by
  intro q _ U X x ζ₀ ζ
  rw [twGen_res]
  exact twGen_zero_indep _ _
end LateralTheory.KummerTheory
