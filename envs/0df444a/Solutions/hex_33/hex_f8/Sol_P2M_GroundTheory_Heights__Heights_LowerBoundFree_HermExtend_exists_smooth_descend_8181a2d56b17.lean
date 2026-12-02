-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_exists_smooth_descend_8181a2d56b17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:15:05.494497+00:00
-- url     : https://prove2.me/submissions/795ff392-67f3-4e94-86e2-01d81a551848

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_ed.hex_60.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isClosed_projImage_37daf6badda4
import Theorems.hex_45.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
import Theorems.hex_a1.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_local_ext_26db762c40e7
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {P : Ideal (MRing ι)} {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ}
open scoped Manifold
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution (hP : IsMultiHomogIdeal P) (hpos : ∀ z ∈ mcPts P, 0 < F z)
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    (hS : SmoothAlong (mcPts P) F) :
    ∃ g : ((Σ k, ι k × ι k) → ℂ) → ℝ, ContDiff ℝ 𝕟 g ∧ ∀ z ∈ mcPts P, g (proj z) = logRatio a F z := by
  classical
  let C := proj '' mcPts P
  let t : ((Σ k, ι k × ι k) → ℂ) → Set ℝ := fun Q => if Q ∈ C then {descend P a F Q} else Set.univ
  have ht : ∀ Q, Convex ℝ (t Q) := fun Q => by
    by_cases h : Q ∈ C
    · simp only [t, if_pos h]; exact convex_singleton _
    · simp only [t, if_neg h]; exact convex_univ
  have Hloc : ∀ Q, ∃ U ∈ 𝓝 Q, ∃ g : ((Σ k, ι k × ι k) → ℂ) → ℝ,
      ContMDiffOn 𝓘(ℝ, (Σ k, ι k × ι k) → ℂ) 𝓘(ℝ, ℝ) 𝕟 g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro Q
    by_cases hQ : Q ∈ C
    · obtain ⟨z₀, hz₀, rfl⟩ := hQ
      obtain ⟨W, hW, g, hg, hgC⟩ := local_ext hP hpos hF hS hz₀
      refine ⟨W, hW, g, contMDiffOn_iff_contDiffOn.2 hg, fun y hy => ?_⟩
      by_cases hy' : y ∈ C
      · simp only [t, if_pos hy']
        exact hgC y ⟨hy, hy'⟩
      · simp only [t, if_neg hy']
        trivial
    · refine ⟨Cᶜ, (isClosed_projImage hP).isOpen_compl.mem_nhds hQ, fun _ => 0, contMDiffOn_const,
        fun y hy => ?_⟩
      simp only [t, if_neg hy]
      trivial
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, (Σ k, ι k × ι k) → ℂ)
    (n := (⊤ : ℕ∞)) ht Hloc
  refine ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun z hz => ?_⟩
  have := hg (proj z)
  have hC : proj z ∈ C := Set.mem_image_of_mem proj hz
  have h2 : t (proj z) = {descend P a F (proj z)} := if_pos hC
  rw [h2, Set.mem_singleton_iff] at this
  rw [this, descend_proj hF hz]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
