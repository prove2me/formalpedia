-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.halfForm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:38.886715+00:00
-- url     : https://prove2.me/submissions/b1ae0104-06e7-425d-acfe-4c77906c52f2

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
import Theorems.hex_85.hex_07.Thm_Formalism_MainNotions_WeightFamilies_halfForm_eq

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
variable {E : Type} [Field E] [NumberField E] {cj : E → E} {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution (β : ModuliIntegralCharts.SymB cj Y) (c c' : 𝓞 E) (hc : (c' : E) = cj (c : E)) (h1 : c + c' = 1)
    (hβ : ∀ a b, ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a b = z) (y : Y) :
    ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) y y / 2 = z := by
  obtain ⟨z, hz⟩ := hβ (c • y) y
  refine ⟨z, ?_⟩
  rw [halfForm_eq β c c' hc h1 y, hz]
  ring
end Formalism.MainNotions.WeightFamilies
