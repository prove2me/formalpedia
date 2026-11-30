-- Prove2me | solution 1 for Formalism.ZF.landauLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T12:09:27.861953+00:00
-- url     : https://prove2.me/submissions/26baab87-dafc-4a1e-a400-40bb18a652d8

import Definitions.hex_f6.hex_43.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivBound
import Definitions.hex_96.hex_d9.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZeroFactor
import Definitions.hex_15.hex_5c.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LandauLocalOf
import Definitions.hex_25.hex_f8.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ThreeFourOne
import Definitions.hex_03.hex_58.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivRight
import Definitions.hex_74.hex_95.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaGrowth
import Definitions.hex_61.hex_1a.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaInvBound
import Definitions.hex_db.hex_47.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_SmallHeight
import Definitions.hex_d5.hex_ee.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZeroFreeOf
import Definitions.hex_a7.hex_8e.Def_Formalism_ZeroFreeRegion_FinalZFR
import Theorems.hex_75.hex_e9.Thm_Formalism_ZF_localZeroExpansionOfFactorization
import Theorems.hex_f0.hex_52.Thm_Formalism_ZF_logDerivBoundOnBall
import Theorems.hex_f5.hex_78.Thm_Formalism_ZF_zeroFactorization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZF
namespace Formalism.ZF
theorem _root_.solution : LandauLocal := localZeroExpansionOfFactorization zeroFactorization logDerivBoundOnBall
end Formalism.ZF
