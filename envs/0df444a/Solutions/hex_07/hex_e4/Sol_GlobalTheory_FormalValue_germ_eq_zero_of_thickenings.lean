-- Prove2me | solution 1 for GlobalTheory.FormalValue.germ_eq_zero_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:39:00.547717+00:00
-- url     : https://prove2.me/submissions/9e615143-ae3c-49fa-9912-5ac6e3c24f93

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_FormalValue_toStkA_map_valR
import Theorems.hex_4e.hex_c6.Thm_GlobalTheory_FormalValue_valR_fromSpecStalk
import Theorems.hex_8d.hex_70.Thm_GlobalTheory_FormalValue_exists_lift_thick
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] (I : Ideal R)
namespace GlobalTheory.FormalValue
theorem _root_.solution (H : Over (Sp R)) [IsLocallyNoetherian H.left] (V : H.left.Opens)
    (a : Γ(H.left, V)) (h : ∀ e, ((fstG I e H).left.app V).hom a = 0) (y : H.left) (hy : y ∈ V)
    (hI : I ≤ (H.hom y).asIdeal) : (H.left.presheaf.germ V y hy).hom a = 0 := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (H.left.fromSpecStalk y ≫ H.hom)
  have hc : H.left.fromSpecStalk y (cpt (H.left.presheaf.stalk y)) = y := Scheme.fromSpecStalk_closedPoint
  have ht : ⊤ ≤ H.left.fromSpecStalk y ⁻¹ᵁ V := (top_le_iff_cpt (A := H.left.presheaf.stalk y) _ V).2 (by
    rw [hc]; exact hy)
  have hJ : I.map φ.hom ≠ ⊤ := by
    have h₁ : H.hom y = Spec.map φ (cpt (H.left.presheaf.stalk y)) := by
      rw [hφ, Scheme.Hom.comp_apply, hc]
    rw [h₁] at hI
    exact fun h₂ => (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (top_le_iff.1 (h₂ ▸ (Ideal.map_le_iff_le_comap.2 hI)))
  rw [← valR_fromSpecStalk y V hy, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hJ, Ideal.mem_iInf]
  intro e
  refine Ideal.pow_le_pow_right (Nat.le_succ e) ?_
  obtain ⟨xe, hxe⟩ := exists_lift_thick I H φ.hom (H.left.fromSpecStalk y) hφ.symm e
  have := isLocalRing_quotient_pow hJ e
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply toStkA_injective
  have hm : (fstG I e H).left (xe (cpt _)) ∈ V := by
    rw [← Scheme.Hom.comp_apply, hxe]; exact top_le_comp ht _ trivial
  refine (toStkA_map_valR (A := H.left.presheaf.stalk y) _ _ V _ ht a).trans (Eq.trans ?_ (map_zero _).symm)
  refine (congrArg (fun q => gs q _ V a) hxe).symm.trans ((gs_pull _ _ _ _ hm _).symm.trans ?_)
  exact (congrArg (gs xe _ _) (h e)).trans (gs_zero _ _ _ hm)
end GlobalTheory.FormalValue
