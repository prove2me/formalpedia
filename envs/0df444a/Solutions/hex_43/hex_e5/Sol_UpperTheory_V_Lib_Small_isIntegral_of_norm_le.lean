-- Prove2me | solution 1 for UpperTheory.V.Lib.Small.isIntegral_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:36:43.384981+00:00
-- url     : https://prove2.me/submissions/e608a30a-b93e-4410-a24a-2a4f31d4b97a

import Mathlib
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfCoeff
import Definitions.hex_17.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenMem
import Definitions.hex_1d.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMulMem
import Definitions.hex_86.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLe
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_e8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_IsIntegralOfNormLe
import Theorems.hex_c5.hex_0f.Thm_UpperTheory_Reformulated_B_S4_isIntegral_of_norm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.Small
namespace UpperTheory.V.Lib.Small
theorem _root_.solution {l : ℕ} [Fact l.Prime] {z : PadicAlgCl l} (hz : ‖z‖ ≤ 1) : IsIntegral ℤ_[l] z :=
  _root_.UpperTheory.Reformulated.B.S4.isIntegral_of_norm_le hz
end UpperTheory.V.Lib.Small
