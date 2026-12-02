-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.resDivPush_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:45:26.391717+00:00
-- url     : https://prove2.me/submissions/b263d0b6-385d-481c-a890-bd176873233f

import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_c7.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushA
import Theorems.hex_22.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_finsum_divSupp_eq
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_inv_one
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_inv_one
import Theorems.hex_21.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_eq_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement)
    (hI : PtsIntegrableStatement) (hC : DivPushCommonProjStatement)
    (hF : DivPushFibreStatement) : ResDivPushStatement := by
  intro K _ ι _ P J n R L A B s r m W BW hP hL hA hB1 hB0 hs hsnc hBW
  obtain ⟨Ψ, hΨ⟩ := hC K ι P n A s hP hs
  rw [hF K ι P J n R L A B s r m W BW Ψ hP hL hA hB1 hB0 hs hsnc hBW hΨ]
  have hv : (fun z => Real.log (B.h z)) = logNorm B.inv 1 :=
    funext fun z => (logNorm_inv_one B z).symm
  have hAr : ∀ W' ∈ divSupp P s, IsHorizontal W' → IsArithVar W' (n + 1) :=
    fun W' hW hH => (divSuppArith K ι P (n + 1) A s W' hP hs hW).1 hH
  simp_rw [finsum_divSupp_eq P s]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun W' hW' => ?_
    rw [Set.Finite.mem_toFinset] at hW'
    have hA' := hAr W' hW'.1 hW'.2
    rw [integral_const_mul, hv, ptsIntegral_eq_at hE hB hA' (hΨ W' hW'.1 hW'.2) hL
      (isSmoothHerm_inv hB1) (isSectionOn_inv_one hA'.2.1.1 hB0)]
    rfl
  · intro W' hW'
    rw [Set.Finite.mem_toFinset] at hW'
    have hA' := hAr W' hW'.1 hW'.2
    rw [hv]
    exact (hI K ι W' n Ψ L B.inv 1 hA' (hΨ W' hW'.1 hW'.2) hL (isSmoothHerm_inv hB1)
      (isSectionOn_inv_one hA'.2.1.1 hB0)).const_mul _
end ReciprocityTheory.ChartRestriction.G.Geo
