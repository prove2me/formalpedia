-- Prove2me | solution 1 for GlobalTheory.SharpBundle.IsFrameAlong.linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:48.755582+00:00
-- url     : https://prove2.me/submissions/14ad833d-1e14-46b1-b73f-414190eb7fb1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoLinCombLamOfAppellHumbert
import Theorems.hex_a1.hex_b8.Thm_GlobalTheory_SharpBundle_differentiableOn_finset_prod
import Theorems.hex_fd.hex_9c.Thm_GlobalTheory_CubeValues_le_preimage_wchart
import Theorems.hex_26.hex_b3.Thm_GlobalTheory_CubeValues_val_linComb
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory
open GlobalTheory.SharpBundle
namespace GlobalTheory.SharpBundle
namespace IsFrameAlong
theorem _root_.solution {g : ℕ} {X Y : Scheme.{0}} (e : (Fin g → ℂ) → (Sp ℂ ⟶ X)) (L : LB Y) {K : Type}
    [Fintype K] (φ : K → (X ⟶ Y)) (ε : K → ℤ) (fr : K → L.ι → (Fin g → ℂ) → ℂ)
    (h : ∀ k, IsFrameAlong (fun z => e z ≫ φ k) L (fr k)) :
    IsFrameAlong e (LB.LinComb L φ ε) (fun (j : K → L.ι) z => ∏ k, fr k (j k) z ^ ε k) := by
  have hc : ∀ (j : K → L.ι) z, ⊤ ≤ e z ⁻¹ᵁ LB.wchart L φ j → ∀ k, ⊤ ≤ (e z ≫ φ k) ⁻¹ᵁ L.U (j k) :=
    fun j z hz => (CubeValues.le_preimage_wchart (e z) L φ j).1 hz
  refine ⟨fun j => ?_, fun j z hz => ?_, fun j j' z hz => ?_⟩
  · refine differentiableOn_finset_prod Finset.univ (fun k (z : Fin g → ℂ) => fr k (j k) z ^ ε k) fun k => ?_
    refine DifferentiableOn.zpow ?_ (Or.inl fun z hz => (h k).2.1 _ _ (hc j z hz k))
    exact ((h k).1 (j k)).mono fun z hz => hc j z hz k
  · exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ ((h k).2.1 _ _ (hc j z hz k))
  · obtain ⟨h1, h2⟩ := (top_le_preimage_inf (e z) _ _).1 hz
    have e1 := CubeValues.val_linComb (e z) valAt'_rules L φ ε j j' h1 h2
    refine Eq.trans ?_ (congrArg (· * ∏ k, fr k (j' k) z ^ ε k) e1.symm)
    show _ = (∏ k, _) * _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_zpow]
    exact congrArg (· ^ ε k) ((h k).2.2 (j k) (j' k) z
      ((top_le_preimage_inf _ _ _).2 ⟨hc j z h1 k, hc j' z h2 k⟩))
end IsFrameAlong
end GlobalTheory.SharpBundle
