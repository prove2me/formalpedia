-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_sub_f29891664221
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:30.311135+00:00
-- url     : https://prove2.me/submissions/d4f0a124-2c69-4e9c-a861-87ac4ad2d09d

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_b3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_good_5585c221903b
import Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558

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
theorem _root_.solution (T : Finset K) (a b : (∀ k, Finset (ι k)) → Ω) (I : ∀ k, Finset (ι k)) :
    projOp y c T (fun J => a J - b J) I = projOp y c T a I - projOp y c T b I := by
  by_cases h : Good y I ∧ ∀ j ∈ T, (I j).card = 1
  · rw [projOp_of_good h.1 h.2, projOp_of_good h.1 h.2, projOp_of_good h.1 h.2]
  · rw [projOp_of_not h, projOp_of_not h, projOp_of_not h, sub_zero]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
