-- Prove2me | solution 1 for LateralTheory.Fin.SpecLie.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:57:31.364159+00:00
-- url     : https://prove2.me/submissions/12929fda-ffe9-4d35-a9ec-d89c6d4ffd6d

import Definitions.hex_68.hex_4e.Def_Development_EtaleCohomology_DivisorCycles_SpecPtPf
import Definitions.hex_70.hex_ae.Def_Development_EtaleCohomology_DivisorCycles_SpecLiePf
import Definitions.hex_18.hex_4b.Def_Development_EtaleCohomology_DivisorCycles_FinSpecLie
import Theorems.hex_ec.hex_cd.Thm_LateralTheory_Fin_SpecLie_etale_spectrum_lie_algebra_instance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SpecLie
namespace LateralTheory.Fin.SpecLie
theorem _root_.solution : LateralTheory.DivDb.SpecLie := etale_spectrum_lie_algebra_instance
end LateralTheory.Fin.SpecLie
