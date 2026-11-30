-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.Qv_int_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:44:25.713144+00:00
-- url     : https://prove2.me/submissions/893a7d8c-fd14-4c2c-8e36-763f647f9b17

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
import Theorems.hex_cc.hex_0c.Thm_Formalism_MainNotions_WeightFamilies_Bv_self
import Theorems.hex_87.hex_5e.Thm_Formalism_MainNotions_WeightFamilies_symB_apply
import Theorems.hex_a5.hex_cb.Thm_Formalism_MainNotions_WeightFamilies_halfForm_int_host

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
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution (D : D7) {n : ℕ} (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (b : BForm D n)
    (hb : ∀ x y : X, ∃ z : ℤ, Bv D b x y = z) (x : X) : ∃ z : ℤ, Qv D b x = z := by
  obtain ⟨z, hz⟩ := halfForm_int_host D (symB D X b) (fun a c => by rw [symB_apply]; exact hb a c) x
  refine ⟨z, ?_⟩
  rw [symB_apply, Bv_self] at hz
  linarith
end Formalism.MainNotions.WeightFamilies
