-- Prove2me | solution 1 for LateralTheory.Fin.DenseAlg.etale_divisibility_chain_of_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:01:05.769056+00:00
-- url     : https://prove2.me/submissions/5c9e0038-f697-4afd-8f7d-38fb29d29e6a

import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
import Definitions.hex_e4.hex_01.Def_Development_EtaleCohomology_DivisorCycles_FinDenseAlg
import Theorems.hex_b1.hex_f5.Thm_LateralTheory_DivDb_Chain_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.DenseAlg
namespace LateralTheory.Fin.DenseAlg
theorem _root_.solution : LateralTheory.DivDb.Chain := by
  apply LateralTheory.DivDb.Chain_of
end LateralTheory.Fin.DenseAlg
