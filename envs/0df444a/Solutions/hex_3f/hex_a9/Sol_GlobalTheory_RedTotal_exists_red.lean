-- Prove2me | solution 1 for GlobalTheory.RedTotal.exists_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:53.423369+00:00
-- url     : https://prove2.me/submissions/ba6de6df-f397-4c2c-9bb5-7491ebb413fb

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Theorems.hex_27.hex_7e.Thm_GlobalTheory_RedTotal_corr_of_levels
import Theorems.hex_cb.hex_21.Thm_GlobalTheory_RedTotal_exists_gen_levels
import Theorems.hex_be.hex_01.Thm_GlobalTheory_RedTotal_formEq_mult
import Theorems.hex_d4.hex_2c.Thm_GlobalTheory_RedTotal_red_of_reduction
import Theorems.hex_12.hex_34.Thm_GlobalTheory_RedTotal_reduction_succ
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_FormalPoint_reduction_hom
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_existsUnique_over_of_isAdicFamily
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.RedTotal
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
variable {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : PreU I D A G) {S : Type} [CommRing S] {φ : R →+* S}
variable [IsLocalRing S]
open FormalPoint
namespace GlobalTheory.RedTotal
theorem _root_.solution [IsAdicComplete (I.map φ) S] (x : Over.mk (spMap φ) ⟶ G) :
    ∃ g : GtPt D (Over.mk (spMap φ)), U.Red x g := by
  have hf : IsAdicFamily (I.map φ) fun e => reduction I x e ≫ (U.gt e).pG.left := fun e => by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [reduction_succ, Category.assoc, U.gt_q]
  obtain ⟨b₀, ⟨hb₁, hb₂⟩, -⟩ := existsUnique_over_of_isAdicFamily (spMap φ) D.P.A.hom hf fun e => by
    have h₁ : (U.gt e).pG.left ≫ D.P.A.hom = (thickObj R I e G).hom ≫ thick R I e := Over.w (U.gt e).pG
    rw [Category.assoc, h₁, ← Category.assoc, reduction_hom, levelMap_thick]
  let T : Over (Spec (CommRingCat.of R)) := Over.mk (spMap φ)
  let b : T ⟶ D.P.A := Over.homMk b₀ hb₁
  have hb : ∀ e, adicLevelι (I.map φ) (e + 1) ≫ b.left = reduction I x e ≫ (U.gt e).pG.left := hb₂
  choose s hs vs using fun χ => exists_gen_levels (I.map φ) D.P.isLB (DegPre.gtφT D T b χ) DegPre.gtε
    (fun e => (U.gt e).t χ) (fun e => (U.gt e).t_gen χ) (reduction I x)
    (fun e => TorusCoord.formEq_of_left b (U.gt e).pG _ _ (hb e) χ) fun e z C hC => by
      rw [reduction_succ]
      exact (val_pull hC _ _ _).symm.trans (val_corr hC (U.gt_t e χ) _)
  have hm : ∀ χ χ' : D.X, LB.Gen.Corr D.P.L _ _ _ _
      (LB.mulGen D.P.L _ _ _ _ (s (χ + χ')) (DegPre.cubAtT D T (DegPre.cT D T χ) (DegPre.cT D T χ') b))
      (LB.mulGen D.P.L _ _ _ _ (s χ) (s χ')) := fun χ χ' => by
    refine corr_of_levels (I.map φ) D.P.isLB (formEq_mult b χ χ')
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (hs _) (DVR.pullGen_isGen _ _ _ _ D.cub.isGen _))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (hs _) (hs _)) fun e z C hC => ?_
    have v : ∀ α, val ((U.gt e).t α) (reduction I x e) z C = val (s α) (adicLevelι (I.map φ) (e + 1)) z C :=
      fun α => by simpa only [Category.id_comp] using vs α e _ (𝟙 _) z C hC
    have m := TorusCoord.val_t_mul (U.gt e) (reduction I x e) χ χ' z C hC
    rw [v, v, v, ← (TorusCoord.comp_eq_of_left b (U.gt e).pG _ _ (hb e)).2 χ χ'] at m
    exact (val_mul hC _ _ _).trans ((congrArg₂ (· * ·) rfl (val_pull hC _ _ _)).trans
      (m.trans (val_mul hC _ _ _).symm))
  refine ⟨⟨b, s, hs, corr_of_val D.P.isLB fun y C hC => ?_, hm⟩,
    red_of_reduction U x _ (fun e => (hb e).symm) fun e χ => vs χ e⟩
  have h := ((val_mul hC _ _ _).trans (congrArg₂ (· * ·) rfl (val_pull hC _ _ _))).symm.trans
    ((val_corr hC (hm 0 0) (𝟙 _)).trans (val_mul hC _ _ _))
  have c0 : DegPre.cT D T 0 = 1 := cPoint_zero T
  have c1 : TorusCoord.cubVal (𝟙 _ ≫ (lift (DegPre.cT D T 0) (lift (DegPre.cT D T 0) b)).left) y C = 1 := by
    rw [c0, Category.id_comp]
    exact (isCub_cubV D.cub hC).face 1 b
  have h' := (congrArg (_ * ·) c1).symm.trans h
  rw [add_zero, _root_.mul_one] at h'
  exact (mul_eq_left.1 h'.symm).trans (val_one _).symm
end GlobalTheory.RedTotal
