-- Prove2me | solution 1 for LateralTheory.Fin.FinPoly.charpoly_eq_of_annihilating_poly_etale_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:56:50.681314+00:00
-- url     : https://prove2.me/submissions/edcc412e-6904-43c2-a749-cbe8247218b2

import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
import Definitions.hex_d7.hex_5c.Def_Development_EtaleCohomology_DivisorCycles_FinFinPoly
import Theorems.hex_6e.hex_a6.Thm_LateralTheory_DivDb_FinPolyPf_FinPoly_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinPoly
namespace LateralTheory.Fin.FinPoly
theorem _root_.solution : LateralTheory.DivDb.FinPoly := by
  apply LateralTheory.DivDb.FinPolyPf.FinPoly_of
end LateralTheory.Fin.FinPoly
