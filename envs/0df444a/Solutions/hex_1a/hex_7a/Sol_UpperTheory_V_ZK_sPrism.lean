-- Prove2me | solution 1 for UpperTheory.V.ZK.sPrism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:34:41.766407+00:00
-- url     : https://prove2.me/submissions/67a71229-08ea-49bc-88ec-8585086879f7

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SPrism
import Theorems.hex_44.hex_93.Thm_UpperTheory_V_ZK_bd_toInh
import Theorems.hex_32.hex_1b.Thm_UpperTheory_V_ZK_conj_toInh
import Theorems.hex_c7.hex_47.Thm_UpperTheory_V_ZK_hbd_hprism
import Theorems.hex_38.hex_0c.Thm_UpperTheory_V_ZK_prism_toInh
import Theorems.hex_86.hex_fb.Thm_UpperTheory_V_ZK_toInh_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.ZK
namespace UpperTheory.V.ZK
theorem _root_.solution : SPrism := by
  intro A _ G _ k m z
  obtain ⟨y, rfl⟩ := toInh_surjective A (m + 1) z
  rw [prism_toInh, bd_toInh, bd_toInh, prism_toInh, conj_toInh, ← map_add, ← map_sub, hbd_hprism]
end UpperTheory.V.ZK
