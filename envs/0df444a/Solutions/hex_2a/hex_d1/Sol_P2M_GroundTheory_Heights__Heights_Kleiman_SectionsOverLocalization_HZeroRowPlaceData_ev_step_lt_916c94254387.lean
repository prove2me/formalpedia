-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_ev_step_lt_916c94254387
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:57.013158+00:00
-- url     : https://prove2.me/submissions/699200ba-712e-41ce-906a-0a60b09b92f7

import Mathlib
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Theorems.hex_01.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_pair_isCell_a3feca91e784
import Theorems.hex_21.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_constD_pair_cec048f1a9a8
import Theorems.hex_18.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_evMap_cechD_77cfd0bad789

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc mIdealOver
  chartRingOver quotPart secOver GlobalSectionsComparisonStatement)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
theorem _root_.solution {z : CechC S ι (MRingOver S ι ⧸ mIdealOver S y) 0} (hz : cechD S ι _ 0 z = 0)
    {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (b : ι k) (hb : c k < b) (hyb : y ⟨k, b⟩ ≠ 0) :
    evMap y (chart c) (z (cell0 c)) =
      evMap y (chart (Function.update c k b)) (z (cell0 (Function.update c k b))) := by
  have hJ : Good y (Function.update (chart c) k {c k, b}) := by
    intro l i hi
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hc _
      · exact hyb
    · rw [Function.update_of_ne hl] at hi
      rw [show i = c l from Finset.mem_singleton.mp hi]
      exact hc l
  set J : Cell K ι 1 := ⟨Function.update (chart c) k {c k, b}, pair_isCell c k b hb.ne⟩ with hJdef
  have h := evMap_cechD z J hJ
  have h0 : cechD S ι _ 0 z J = 0 := congrFun hz J
  rw [h0, map_zero, constD_pair _ J c k b hb rfl] at h
  exact (sub_eq_zero.mp h.symm).symm
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
