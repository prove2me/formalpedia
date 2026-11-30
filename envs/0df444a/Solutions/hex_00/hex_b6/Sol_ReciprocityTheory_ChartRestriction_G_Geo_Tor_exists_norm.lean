-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:25:48.555804+00:00
-- url     : https://prove2.me/submissions/88785cfe-5dec-47fe-9b5f-af8e3485255e

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_cb.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_end
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T : Over S}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (φ : A ⟶ A) [IsMonHom φ] {a b : ℕ} {a' b' : ℤ} (ha : a' = a) (hb : b' = b)
    (g : GenOf L.L fun _ _ h => h (𝟙 A.left) ^ a * (h φ.left ^ b)⁻¹) :
    ∃ α : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a', -b']), α.IsGen ∧ ∀ w I, Good L.L w I →
      val α (𝟙 _ ≫ eSec A) w I = val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig (𝟙 _) w I ^ (a' - b') := by
  have pe : ∀ {T : Over S} (y : T ⟶ A) U [CommGroup U] h, _ := fun y => prod_end φ ha hb y
  obtain ⟨u, hu⟩ := g.gen L.isLB (φ := ![𝟙 A.left, φ.left]) (ε := ![a', -b']) fun U _ h => by
    simpa only [Over.id_left, Category.id_comp] using pe (𝟙 A) U h
  let R : LB.Gen (LB.LinComb L.L (fun _ : PUnit => A.hom ≫ eSec A) fun _ => a' - b') :=
    LB.pullGen L.L _ _ (rigPow A L.L L.rig (a' - b')) A.hom
  have hR : (rigPow A L.L L.rig (a' - b')).IsGen := isGen_of_gm _ fun w j j' h h' => (map_zpow _ _ _).trans
    ((congrArg (· ^ (a' - b')) (gen_trans (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rigGen (𝟙 _) w h h')).trans
      ((mul_zpow _ _ _).trans (congrArg₂ (· * ·) (by rw [trF, trF, Fintype.prod_unique, Fintype.prod_unique, zpow_one])
        (map_zpow _ _ _).symm)))
  obtain ⟨t, ht, v⟩ := exists_gen L.isLB (φ' := ![𝟙 A.left, φ.left]) (ε' := ![a', -b']) (fun U _ h => by
      refine (prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := PUnit) (U := U) _ (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := U) _ rfl
        (prod_neg _ _ (pe (1 : A ⟶ A) U h))) (Fintype.prod_unique _)).trans ?_
      rw [MonObj.one_comp, _root_.mul_assoc]
      refine mul_eq_left.2 (inv_mul_eq_one.2 ?_)
      show _ = h (1 : A ⟶ A).left ^ (a' - b')
      rw [ha, hb, zpow_sub, zpow_natCast, zpow_natCast])
    (LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ u (LB.invGen L.L _ _ (LB.pullGen L.L _ _ u (1 : A ⟶ A).left))) R)
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ hu (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hu _)))
      (pullGen_isGen _ _ _ _ hR _))
  refine ⟨t, ht, fun w I hI => ?_⟩
  have e₀ : (𝟙 _ ≫ eSec A) ≫ A.hom = 𝟙 S := by rw [Category.id_comp]; exact Over.w (η[A])
  have e₁ : (𝟙 _ ≫ eSec A) ≫ (1 : A ⟶ A).left = 𝟙 _ ≫ eSec A := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eSec A) e₀)
  rw [v _ _ w I hI, val_mul hI, val_mul hI, val_inv, val_pull hI, e₁, mul_inv_cancel, _root_.one_mul, val_pull hI, e₀]
  exact map_zpow _ _ _
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
