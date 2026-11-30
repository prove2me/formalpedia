-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.LeafComp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:47:43.192896+00:00
-- url     : https://prove2.me/submissions/bd7f4027-7327-44e1-a089-d1283277eb69

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_de.hex_3c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCompPf
import Theorems.hex_c1.hex_5b.Thm_LateralTheory_CohomologicalPurity_Hz_good_iso
import Theorems.hex_32.hex_67.Thm_LateralTheory_CohomologicalPurity_Hz_good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution : LeafComp := ⟨good_iso, good_comp⟩
end LateralTheory.CohomologicalPurity.Hz
