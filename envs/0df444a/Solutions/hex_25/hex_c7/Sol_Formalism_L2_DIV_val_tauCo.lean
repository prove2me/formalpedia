-- Prove2me | solution 1 for Formalism.L2.DIV.val_tauCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:23:36.095158+00:00
-- url     : https://prove2.me/submissions/557d5b5b-8b4d-4a53-a6d4-0aadfb390984

import Mathlib
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_98.hex_56.Def_Formalism_LocalToGlobal_UnitaryNorms_IotaABijective
import Definitions.hex_23.hex_3c.Def_Formalism_QuotientMetricDivisors_RatHermLcvTwist
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
import Theorems.hex_02.hex_ae.Thm_Formalism_L2_DIV_tauLL_coe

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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Host Formalism.DivisionValues
namespace Formalism.L2.DIV
theorem _root_.solution (ι : Qb →+* ℂ) {L LL : Fld} [Normal ℚ LL] (h : L ≤ LL) (s : L →ₐ[ℚ] Qb) (x : L) :
    CoF.val ι LL (tauCo ι h s x) = s x := tauLL_coe h s x
end Formalism.L2.DIV
