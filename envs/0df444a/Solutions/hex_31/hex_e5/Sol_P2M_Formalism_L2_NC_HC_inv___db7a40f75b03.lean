-- Prove2me | solution 1 for P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:50:16.414895+00:00
-- url     : https://prove2.me/submissions/41b7c306-f68c-4c76-8fe5-452ec5db0bd2

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.NC
namespace HC
theorem _root_.solution (χ : HC E) : (χ⁻¹).χ = χ.χ⁻¹ := rfl
end HC
end Formalism.L2.NC
