-- Prove2me | solution 1 for KStar.TotallyRealRoots.galImage_eq_levelGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:48.066235+00:00
-- url     : https://prove2.me/submissions/e75e481b-9ba2-405e-90e6-6530736a775c

import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
import Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
import Definitions.hex_41.hex_d8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LevelLift
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Theorems.hex_bd.hex_1e.Thm_KStar_TotallyRealRoots_galImage_le_levelGroup
import Theorems.hex_5b.hex_4d.Thm_KStar_TotallyRealRoots_levelGroup_le_galImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
namespace KStar.TotallyRealRoots
theorem _root_.solution (E : IntermediateField ℚ K) :
    galImage l E = levelGroup l N (fieldSubgroup N K E) :=
  le_antisymm (galImage_le_levelGroup E) (levelGroup_le_galImage E)
end KStar.TotallyRealRoots
