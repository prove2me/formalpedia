-- Prove2me | solution 1 for GlobalTheory.existsUnique_torsion_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:45.975469+00:00
-- url     : https://prove2.me/submissions/37d25c1f-1581-489f-9c7d-47856c6972a0

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteOfIsClosedSplitTorusOfPowEqOne
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Theorems.hex_a8.hex_73.Thm_GlobalTheory_TorsionLift_existsUnique_residue
import Theorems.hex_59.hex_3d.Thm_GlobalTheory_TorsionLift_ptsEquiv_left
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open TorsionLift
namespace GlobalTheory
theorem _root_.solution (W : Type) [CommRing W] [IsLocalRing W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (S : Scheme.{0}) (G : Over S) [GrpObj G]
    [IsCommMonObj G] [Smooth G.hom] (p : Spec (CommRingCat.of W) ⟶ S) (N : ℕ)
    (hN : IsUnit (N : W))
    (x₀ : Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue W)) ≫ p) ⟶ G)
    (hx₀ : x₀ ^ N = 1) : ∃! x : Over.mk p ⟶ G, x ^ N = 1 ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue W)) ≫ x.left = x₀.left := by
  have : Smooth ((Over.pullback p).obj G).hom := by
    show Smooth (pullback.snd G.hom p)
    infer_instance
  have hres : (sp (R₀ := W) (ResidueField W)).hom ≫ p =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue W)) ≫ p := rfl
  have hW : (sp (R₀ := W) W).hom ≫ p = p := by
    show Spec.map (CommRingCat.ofHom (algebraMap W W)) ≫ p = p
    simp
  have hleft : ∀ y' : sp (R₀ := W) W ⟶ (Over.pullback p).obj G,
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue W)) ≫
          (ptsEquiv p G (sp (R₀ := W) W) p hW y').left =
        (ptsEquiv p G (sp (R₀ := W) (ResidueField W)) _ hres
          (spMap (Algebra.ofId W (ResidueField W)) ≫ y')).left := fun y' => by
    rw [ptsEquiv_left, ptsEquiv_left, Over.comp_left, spMap_left, Category.assoc]
    rfl
  obtain ⟨y, ⟨hy1, hy2⟩, huniq⟩ := existsUnique_residue ((Over.pullback p).obj G) hN
    ((ptsEquiv p G (sp (R₀ := W) (ResidueField W)) _ hres).symm x₀)
    (by rw [← map_pow, hx₀, map_one])
  refine ⟨ptsEquiv p G (sp (R₀ := W) W) p hW y, ⟨by rw [← map_pow, hy1, map_one], ?_⟩, ?_⟩
  · rw [hleft y, hy2, MulEquiv.apply_symm_apply]
  · rintro x ⟨hx1, hx2⟩
    apply (ptsEquiv p G (sp (R₀ := W) W) p hW).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply huniq
    refine ⟨by rw [← map_pow, hx1, map_one], ?_⟩
    apply (ptsEquiv p G (sp (R₀ := W) (ResidueField W)) _ hres).injective
    rw [MulEquiv.apply_symm_apply]
    ext1
    rw [← hleft, MulEquiv.apply_symm_apply]
    exact hx2
end GlobalTheory
