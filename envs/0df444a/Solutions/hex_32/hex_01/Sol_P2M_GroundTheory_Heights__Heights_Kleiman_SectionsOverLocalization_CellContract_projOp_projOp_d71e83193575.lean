-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_projOp_d71e83193575
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:23.355848+00:00
-- url     : https://prove2.me/submissions/92426628-4cca-43fb-bec5-f0767e3ba66f

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04
import Theorems.hex_8c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_setC_ab4d59ea9e56
import Theorems.hex_b3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_good_5585c221903b
import Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
import Theorems.hex_77.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_setC_b9a75d4093f7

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
omit [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (f : (∀ k, Finset (ι k)) → Ω) (T : Finset K) {k : K}
    (hk : k ∉ T) (I : ∀ k, Finset (ι k)) :
    projOp y c T (projOp y c {k} f) I = projOp y c (insert k T) f I := by
  by_cases h : Good y I ∧ ∀ j ∈ insert k T, (I j).card = 1
  · rw [projOp_of_good h.1 (fun j hj => h.2 j (Finset.mem_insert_of_mem hj)),
      projOp_of_good (good_setC hc h.1 T), setC_setC hk, projOp_of_good h.1 h.2]
    intro j hj
    rw [Finset.mem_singleton] at hj
    rw [hj, setC_apply_not_mem hk]
    exact h.2 k (Finset.mem_insert_self _ _)
  · rw [projOp_of_not h]
    by_cases h' : Good y I ∧ ∀ j ∈ T, (I j).card = 1
    · rw [projOp_of_good h'.1 h'.2, projOp_of_not]
      rintro ⟨-, h2⟩
      apply h
      refine ⟨h'.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        have := h2 k (Finset.mem_singleton_self k)
        rwa [setC_apply_not_mem hk] at this
      · exact h'.2 j hj
    · rw [projOp_of_not h']
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
