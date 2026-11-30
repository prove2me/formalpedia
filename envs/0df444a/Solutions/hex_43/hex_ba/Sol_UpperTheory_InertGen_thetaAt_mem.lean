-- Prove2me | solution 1 for UpperTheory.InertGen.thetaAt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:52:37.319531+00:00
-- url     : https://prove2.me/submissions/e308ad75-c18d-45be-b216-b5b253954cba

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_ea.hex_47.Thm_UpperTheory_InertGen_adjoin_thetaAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ)
namespace UpperTheory.InertGen
theorem _root_.solution (l : ℕ) : thetaAt H l ∈ inertField H l := by
  rw [← adjoin_thetaAt]; exact mem_adjoin_simple_self _ _
end UpperTheory.InertGen
