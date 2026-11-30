-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.PPv_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:45.001589+00:00
-- url     : https://prove2.me/submissions/890585fa-d97c-4ba2-af15-515671e0cdbd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Theorems.hex_a9.hex_fb.Thm_Formalism_MainNotions_WeightFamilies_one_le_zBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution {D : D7} (L : SizeData₂ D) {C C' A A' : ℝ} (h0 : 0 ≤ C) (hC : C ≤ C') (hA : A ≤ A') :
    PPv D L C A ≤ PPv D L C' A' := by
  unfold PPv
  have hZ := one_le_zBase L
  have h1 : zBase L ^ A ≤ zBase L ^ A' := Real.rpow_le_rpow_of_exponent_le hZ hA
  have h2 : 0 ≤ zBase L ^ A := Real.rpow_nonneg (by linarith) _
  calc C * zBase L ^ A ≤ C * zBase L ^ A' := mul_le_mul_of_nonneg_left h1 h0
    _ ≤ C' * zBase L ^ A' := mul_le_mul_of_nonneg_right hC (le_trans h2 h1)
end Formalism.MainNotions.WeightFamilies
