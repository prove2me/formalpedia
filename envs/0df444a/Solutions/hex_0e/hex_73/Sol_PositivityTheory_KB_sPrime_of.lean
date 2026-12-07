-- Prove2me | solution 1 for PositivityTheory.KB.sPrime_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:52.16008+00:00
-- url     : https://prove2.me/submissions/de78e4ad-6581-4fdd-9d75-a6cbe8bbf40e

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_e6.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrincipalPrimes_ExistsPrincipal
import Definitions.hex_15.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrincipalPrimes_SPrimeOf
import Theorems.hex_50.hex_71.Thm_PositivityTheory_KB_PrincipalPrimes_exists_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SPrime := fun L _ _ => PrincipalPrimes.exists_prime L 25
end PositivityTheory.KB
