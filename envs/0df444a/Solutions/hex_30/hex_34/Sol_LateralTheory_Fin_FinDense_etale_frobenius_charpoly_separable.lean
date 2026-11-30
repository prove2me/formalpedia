-- Prove2me | solution 1 for LateralTheory.Fin.FinDense.etale_frobenius_charpoly_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:55:00.616237+00:00
-- url     : https://prove2.me/submissions/060936a0-58db-4ff7-9413-4c80464ecfe2

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
import Theorems.hex_b0.hex_4b.Thm_LateralTheory_DivDb_SepPoly_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinDense
namespace LateralTheory.Fin.FinDense
theorem _root_.solution : LateralTheory.DivDb.SepPoly := by
  apply LateralTheory.DivDb.SepPoly_of
end LateralTheory.Fin.FinDense
