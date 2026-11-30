-- Prove2me | solution 1 for LateralTheory.Q.SRelT.gen_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:30.325048+00:00
-- url     : https://prove2.me/submissions/0b144ccb-b633-47cf-8797-834c768cef58

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_8f.hex_56.Thm_LateralTheory_Q_SRelT_gen_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
namespace LateralTheory.Q.SRelT
theorem _root_.solution (k G : Type) [CommRing k] [Group G] [Subsingleton G] (n : ℕ) :
    Gen (groupHomology (Rep.trivial k G k) (n + 1)) 0 := by
  have := ModuleCat.subsingleton_of_isZero (isZero_groupHomology_succ_of_subsingleton (Rep.trivial k G k) n)
  exact gen_zero
end LateralTheory.Q.SRelT
