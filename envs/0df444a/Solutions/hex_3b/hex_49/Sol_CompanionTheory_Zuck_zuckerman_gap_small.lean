-- Prove2me | solution 1 for CompanionTheory.Zuck.zuckerman_gap_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:30:20.563581+00:00
-- url     : https://prove2.me/submissions/fdcecc34-11f1-4915-bfd7-2d088b6dbc71

import Definitions.hex_f9.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanIngredients
import Definitions.hex_0a.hex_ed.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanLibraryBounds
import Definitions.hex_7f.hex_34.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_Bridge
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Theorems.hex_f8.hex_44.Thm_CompanionTheory_Zuck_zuckSm_of
import Theorems.hex_02.hex_49.Thm_CompanionTheory_Zuck_zuckerman_ingredients
import Theorems.hex_48.hex_3e.Thm_CompanionTheory_Zuck_zuckerman_library_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Zuck
namespace CompanionTheory.Zuck
theorem _root_.solution : ZuckSm thr := zuckSm_of zuckerman_ingredients zuckerman_library_bounds
end CompanionTheory.Zuck
