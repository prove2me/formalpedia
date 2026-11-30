-- Prove2me | solution 1 for GlobalTheory.ConstGrp.cubV_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:09:31.53642+00:00
-- url     : https://prove2.me/submissions/f4e1431f-718d-4c5b-a8bf-bc0be8a2fbcf

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_19.hex_0b.Thm_GlobalTheory_ConstGrp_map_push
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_ed.hex_57.Thm_GlobalTheory_EvenPull_pmaps_of_section
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left} (gp : IsGrpPullback G' G f F)
namespace GlobalTheory.ConstGrp
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme G') {L : RigLB G} {L' : RigLB G'} (c : CubicalStr G L)
    (c' : CubicalStr G' L') {w : LB.Iso L'.L (L.L.pull F)} (hw : PGen w) {T : Over S'} (x x' y : T ⟶ G') {z : T.left}
    {J J'} (hJ : Good L.L z J) (hJ' : Good L'.L z J') (h : (T.left ⟶ G'.left) → (T.left.presheaf.stalk z)ˣ)
    (hh : ∀ q, h q = gw w q z (J (q ≫ F)) (J' q)) :
    cubV c (T := Over.mk (T.hom ≫ f)) z J (pushHom gp T x) (pushHom gp T x') (pushHom gp T y) =
      (h (x * x' * y).left * (h (x * x').left)⁻¹ * (h (x * y).left)⁻¹ * (h (x' * y).left)⁻¹ * h x.left * h x'.left *
        h y.left * (h (1 : T ⟶ G').left)⁻¹) * cubV c' z J' x x' y := by
  have hψ : ∀ I : thK, thφ G' (x3 G') I ≫ F = (cubeMapOf gp).F3 ≫ thφ G (x3 G) I :=
    fun I => (cubeMapOf gp).psum_comm I.down
  have q : ∀ {T : Over S'} (x x' y : T ⟶ G'), (lift x (lift x' y)).left ≫ (cubeMapOf gp).F3 =
      (lift (pushHom gp T x) (lift (pushHom gp T x') (pushHom gp T y))).left := fun {T} x x' y => by
    have e : (Over.map f).map (lift x (lift x' y)) ≫
        lift (pushHom gp _ (x3 G' 0)) (lift (pushHom gp _ (x3 G' 1)) (pushHom gp _ (x3 G' 2))) =
        lift (pushHom gp T x) (lift (pushHom gp T x') (pushHom gp T y)) := by
      rw [comp_lift, comp_lift, map_push, map_push, map_push]
      simp [x3]
    exact congrArg (fun q => q.left) e
  let o : 𝟙_ (Over S') ⟶ G' := 1
  have H : PMaps w (thφ G' (x3 G')) (thφ G (x3 G)) thε c'.t c.t (cubeMapOf gp).F3 :=
    EvenPull.pmaps_of_section hw L.isLB L'.isLB _ hψ _ c'.isGen _ c.isGen
      ((snd G' (G' ⊗ G')).left ≫ (snd G' G').left ≫ G'.hom) (lift o (lift o o)).left
      (by rw [Over.w, Over.w]; exact Over.w _)
      (surj_comp (surj_snd hG hA _) (surj_comp (surj_snd hG hA _) (hG _ _ hA).2)) fun y J J' hJ hJ' => by
        rw [q]
        have e₁ : cubV c (T := Over.mk ((𝟙_ (Over S')).hom ≫ f)) y J (pushHom gp _ o) (pushHom gp _ o)
            (pushHom gp _ o) = 1 := by
          rw [map_one]
          exact (isCub_cubV c (T := Over.mk ((𝟙_ (Over S')).hom ≫ f)) hJ).face _ _
        have e₂ := prod_cub o o o (fun q => gw w q y (J (q ≫ F)) (J' q))
        have e₃ : cubV c' y J' o o o = 1 := (isCub_cubV c' hJ').face _ _
        refine e₁.trans (Eq.trans ?_ (congrArg₂ (· * ·) e₂ e₃).symm)
        simp [o]
  have e := CubTransport.val_pmaps hψ H (lift x (lift x' y)).left hJ hJ'
  rw [q] at e
  obtain rfl : h = _ := funext hh
  exact e.trans (congrArg₂ (· * ·) (prod_cub x x' y (fun q => gw w q z (J (q ≫ F)) (J' q))) rfl)
end GlobalTheory.ConstGrp
