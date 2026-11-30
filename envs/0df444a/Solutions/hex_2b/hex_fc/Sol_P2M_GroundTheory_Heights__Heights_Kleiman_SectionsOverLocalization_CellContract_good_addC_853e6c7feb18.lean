-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_addC_853e6c7feb18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:55.958126+00:00
-- url     : https://prove2.me/submissions/5ca0cbb1-711d-45c9-961f-24ed7747bcb4

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_91.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830
import Theorems.hex_7a.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_of_ne_e0f2e14243a2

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
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {I : ∀ k, Finset (ι k)} (hI : Good y I) (k : K) :
    Good y (addC c I k) := by
  refine ⟨fun l => ?_, fun l j hj => ?_⟩
  · by_cases hl : l = k
    · subst hl; rw [addC_apply_self]; exact Finset.insert_nonempty _ _
    · rw [addC_apply_of_ne c I hl]; exact hI.1 l
  · by_cases hl : l = k
    · subst hl
      rw [addC_apply_self, Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hc l
      · exact hI.2 l j hj
    · rw [addC_apply_of_ne c I hl] at hj; exact hI.2 l j hj
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
