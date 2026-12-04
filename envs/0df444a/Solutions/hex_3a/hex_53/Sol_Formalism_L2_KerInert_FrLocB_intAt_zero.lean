-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.intAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:30:11.224391+00:00
-- url     : https://prove2.me/submissions/43c9bb3d-9ff1-43b2-9def-421df0f0a52e

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_c6.hex_c4.Thm_Formalism_L2_KerInert_FrLocB_intAt_of_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution : IntAt p (0 : K) := intAt_of_int p isIntegral_zero
end Formalism.L2.KerInert.FrLocB
