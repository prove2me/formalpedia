-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:53:45.925579+00:00
-- url     : https://prove2.me/submissions/71c67d13-7ee3-4c63-bdcc-7bc6c0cab526

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Theorems.hex_90.hex_5b.Thm_GlobalTheory_UT_PullDescent_map_fstG
import Theorems.hex_b1.hex_45.Thm_GlobalTheory_UT_PullDescent_aV_cube
import Theorems.hex_ed.hex_0b.Thm_GlobalTheory_UT_PullDescent_aV_even
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_EndTorus_connectedSpace_thickening
import Theorems.hex_1f.hex_51.Thm_GlobalTheory_GroupConn_connectedSpace_of_section
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_59.hex_80.Thm_GlobalTheory_TorusInvariance_gm_pullTop
import Theorems.hex_0b.hex_2c.Thm_GlobalTheory_TorusInvariance_pG_congr
import Theorems.hex_15.hex_ed.Thm_GlobalTheory_TorusInvariance_ratio_eq_one
import Theorems.hex_9f.hex_cd.Thm_GlobalTheory_TorusInvariance_tri_congr
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_5d.hex_0f.Thm_GlobalTheory_UT_PullDescent_exists_descend
import Theorems.hex_40.hex_17.Thm_GlobalTheory_UT_PullDescent_exists_ratio
import Theorems.hex_28.hex_66.Thm_GlobalTheory_UT_PullDescent_exists_transport
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
open TorusInvariance WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) {K : Type} [Fintype K] {ε : K → ℤ}
variable (a : K → (G ⟶ G)) [∀ k, IsMonHom (a k)] (β : LB.Gen (LB.LinComb U.LG.L (fun k => (a k).left) ε))
  (hβ : β.IsGen) (nβ : ∀ y J, Good U.LG.L y J → val β (eSec G) y J = 1)
include hβ nβ
omit hβ nβ
variable (b : K → (D.toPre.P.A ⟶ D.toPre.P.A))
  (hq : ∀ e k, (Over.pullback (thick R I e)).map (a k) ≫ (U.gt e).q =
    (U.gt e).q ≫ (Over.pullback (thick R I e)).map (b k))
set_option maxHeartbeats 800000
include hβ nβ hq
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution (hG : GlobalFnsSt) (hS : IsSemiAbelian G) [IsAdicComplete I R] (e : ℕ) :
    ∃ s : LB.Gen (LB.LinComb D.toPre.P.L (fun k => (fstG I e D.toPre.P.A).left ≫ (b k).left) ε), s.IsGen ∧
      ∀ (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G).left) (z : Z) (J) (N), Good D.toPre.P.L z J →
        Good U.LG.L z N → val s (x ≫ (U.gt e).q.left) z J = aV U a β e z J N x := by
  have := (U.gt e).q_hom
  have := (U.gt e).i_hom
  have := (U.gt e).q_flat
  have := (U.gt e).q_surj
  have := (U.gt e).q_affine
  have := hS.geomConnected
  have := EndTorus.connectedSpace_thickening I e
  have : GeometricallyConnected (thickObj R I e G).hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.hom (thick R I e)))
  have : ConnectedSpace (thickObj R I e G).left :=
    GroupConn.connectedSpace_of_section (thickObj R I e G).hom (η : 𝟙_ _ ⟶ thickObj R I e G).left (Over.w _)
  obtain ⟨t, ht, hv⟩ := exists_transport U.LG.isLB D.toPre.P.isLB (U.w_gen e) (Y := (thickObj R I e G).left)
    (fun k => ((Over.pullback (thick R I e)).map (a k)).left)
    (φf := fun k => (fstG I e G).left ≫ (a k).left)
    (φp := fun k => (U.gt e).q.left ≫ (fstG I e D.toPre.P.A).left ≫ (b k).left) (fun k => map_fstG e (a k))
    (fun k => (Category.assoc _ _ _).symm.trans ((congrArg (fun q => q.left ≫ (fstG I e D.toPre.P.A).left)
      (hq e k)).trans ((Category.assoc _ _ _).trans (congrArg ((U.gt e).q.left ≫ ·) (map_fstG e (b k))))))
    (LB.pullGen U.LG.L _ _ β (fstG I e G).left) (pullGen_isGen _ _ _ _ hβ _)
  have hv' : ∀ (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G).left) (z : Z) (J) (N), Good D.toPre.P.L z J →
      Good U.LG.L z N → val t x z J = aV U a β e z J N x := fun Z x z J N hJ hN =>
    (hv Z x z N J hN hJ).trans (congrArg (· * _) (val_pull hN _ _ _))
  have h1 : ∀ {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (τ : Z ⟶ splitTorus _ D.toPre.X),
      (τ ≫ (U.gt e).i) ≫ (U.gt e).q = (1 : Z ⟶ thickObj R I e G) ≫ (U.gt e).q := fun τ => by
    rw [Category.assoc, (U.gt e).isKernel.w, MonObj.one_comp, ← Category.assoc, comp_toUnit, Hom.one_def]
  have h2 : ∀ {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (τ : Z ⟶ splitTorus _ D.toPre.X) k,
      ((τ ≫ (U.gt e).i) ≫ (Over.pullback (thick R I e)).map (a k)) ≫ (U.gt e).q =
        ((1 : Z ⟶ thickObj R I e G) ≫ (Over.pullback (thick R I e)).map (a k)) ≫ (U.gt e).q := fun τ k => by
    rw [Category.assoc, hq, ← Category.assoc, h1, Category.assoc, Category.assoc, hq]
  obtain ⟨ρ, hρ⟩ := exists_ratio D.toPre.P.isLB t ht
    ((fst (splitTorus _ D.toPre.X) (thickObj R I e G) ≫ (U.gt e).i) * snd _ _).left (snd _ (thickObj R I e G)).left
    (fun k => by
      have : ((fst (splitTorus _ D.toPre.X) (thickObj R I e G) ≫ (U.gt e).i) * snd _ _) ≫ (U.gt e).q =
          snd _ _ ≫ (U.gt e).q := by rw [MonObj.mul_comp, h1, ← MonObj.mul_comp, _root_.one_mul]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun q => q.left ≫ (fstG I e D.toPre.P.A).left ≫ (b k).left)
        this).trans (Category.assoc _ _ _)))
  have key : ∀ (Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (τ : Z ⟶ splitTorus _ D.toPre.X)
      (y : Z ⟶ thickObj R I e G) (z : Z.left) (J), Good D.toPre.P.L z J → val t ((τ ≫ (U.gt e).i) * y).left z J =
        gm (𝟙 Z.left) z ⊤ (pullTop (lift τ y) ρ) * val t y.left z J := fun Z τ y z J hJ => by
    have := hρ _ (lift τ y).left z J hJ
    rwa [← Over.comp_left, ← Over.comp_left, lift_snd, MonObj.comp_mul, lift_fst_assoc, lift_snd,
      ← gm_pullTop] at this
  have triv := ratio_eq_one (U.gt e).i ρ (fun Z z => by
    choose J hJ using fun χ : Z.left ⟶ D.toPre.P.A.left => exists_chart D.toPre.P.isLB (χ z)
    choose N hN using fun χ : Z.left ⟶ G.left => exists_chart U.LG.isLB (χ z)
    refine ⟨aV U a β e z J N, fun τ y => ?_, fun τ τ' y => ?_, fun τ => ?_⟩
    · rw [← hv' _ _ z J N hJ hN, ← hv' _ _ z J N hJ hN]
      exact key Z τ y z J hJ
    · rw [aV_cube U a β hβ nβ hG e _ hJ hN, aV_cube U a β hβ nβ hG e _ hJ hN]
      refine Finset.prod_congr rfl fun k _ => ?_
      exact congrArg (fun q => val (L := D.toPre.P.L) (φ := thφ D.toPre.P.A (x3 D.toPre.P.A)) (ε := thε)
        D.toPre.cub.t q z J ^ ε k) (tri_congr (U.gt e) (y ≫ (Over.pullback (thick R I e)).map (a k)) (h2 τ k) (h2 τ' k))
    · rw [aV_even U a β hβ nβ hG e _ hJ hN, aV_even U a β hβ nβ hG e _ hJ hN, mul_right_comm, ← _root_.mul_assoc]
      refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)
      exact congrArg (fun q => val D.toPre.sym q z J ^ ε k) (pG_congr (U.gt e) (h2 τ k)))
  obtain ⟨s, hs, vs⟩ := exists_descend D.toPre.P.isLB (U.gt e).q.left
    (fun k => (fstG I e D.toPre.P.A).left ≫ (b k).left) t ht (fun Z g₁ g₂ z J hJ h => by
      let Z' : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := Over.mk (g₂ ≫ (thickObj R I e G).hom)
      let k₂ : Z' ⟶ thickObj R I e G := Over.homMk g₂ rfl
      let k₁ : Z' ⟶ thickObj R I e G := Over.homMk g₁ (by
        change g₁ ≫ (thickObj R I e G).hom = g₂ ≫ (thickObj R I e G).hom
        rw [← Over.w (U.gt e).q, reassoc_of% h])
      have e' : k₁ ≫ (U.gt e).q = k₂ ≫ (U.gt e).q := Over.OverMorphism.ext h
      have w : (k₁ * k₂⁻¹) ≫ (U.gt e).q = toUnit Z' ≫ η[thickObj R I e D.toPre.P.A] := by
        rw [MonObj.mul_comp, GrpObj.inv_comp, e', mul_inv_cancel]
        rfl
      have ht : ((U.gt e).isKernel.lift _ _ w ≫ (U.gt e).i) * k₂ = k₁ := by
        rw [(U.gt e).isKernel.lift_fst, inv_mul_cancel_right]
      have := key Z' ((U.gt e).isKernel.lift _ _ w) k₂ z J hJ
      rw [ht, triv, map_one, _root_.one_mul] at this
      exact this)
  exact ⟨s, hs, fun Z x z J N hJ hN => (vs Z x z J hJ).trans (hv' Z x z J N hJ hN)⟩
end GlobalTheory.UT.PullDescent
