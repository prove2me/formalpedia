-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.val_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:10:14.012137+00:00
-- url     : https://prove2.me/submissions/ab0e9402-1d52-4c52-8c52-06e4098964c7

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_62.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_const
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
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
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {T : Over S} {k : ℕ} {x : T ⟶ A} (hx : x ^ k = 1) {K : Type}
    [Fintype K] {φ : K → ((T ⊗ A).left ⟶ A.left)} {ε : K → ℤ} (u : LB.Gen (LB.LinComb L.L φ ε)) (hu : u.IsGen)
    (hF : ∀ (U : Type) [CommGroup U] (h : ((T ⊗ A).left ⟶ A.left) → U), ∏ i, h (φ i) ^ ε i =
      h (snd T A).left ^ k * (h ((fst T A ≫ x) * snd T A).left ^ k)⁻¹)
    {T' : Over S} (σ : T' ⟶ T) (y : T' ⟶ A) {z : T'.left} {J} (hJ : Good L.L z J) :
    val u (lift σ y).left z J = val u (lift σ 1).left z J * cubN (cubV c z J) k 1 (σ ≫ x) y := by
  have C : IsCub (cubV c z J) := isCub_cubV c hJ
  obtain ⟨t, ht, vt⟩ := exists_cubN c (1 : T ⊗ A ⟶ A) (fst T A ≫ x) (snd T A) k
  let n : T ⊗ A ⟶ T ⊗ A := lift (fst T A) 1
  have hn : ∀ y : T' ⟶ A, (lift σ y).left ≫ n.left = (lift σ 1).left := fun y => by
    rw [← Over.comp_left, comp_lift, lift_fst, MonObj.comp_one]
  have vt' : ∀ y : T' ⟶ A, val t (lift σ y).left z J = cubN (cubV c z J) k 1 (σ ≫ x) y := fun y => by
    rw [vt _ _ z J hJ, MonObj.comp_one, lift_fst_assoc, lift_snd]
  have key := ratio_const hG hA L.isLB (fun U _ h => by
      have e₁ : n ≫ snd T A = 1 := lift_snd _ _
      have e₂ : n ≫ ((fst T A ≫ x) * snd T A) = fst T A ≫ x := by
        rw [MonObj.comp_mul, lift_fst_assoc, e₁, _root_.mul_one]
      have p := hF U fun q => h (n.left ≫ q)
      rw [← Over.comp_left, ← Over.comp_left, e₁, e₂] at p
      refine (prod_sum₂ (K := K) (K' := Fin 8) (U := U) _ p (Fin.prod_univ_eight _)).trans (Eq.trans ?_ (hF U h).symm)
      simp only [Sum.elim_inr, Matrix.cons_val]
      rw [← MonObj.comp_pow, hx, MonObj.comp_one, _root_.one_mul (1 : T ⊗ A ⟶ A), _root_.one_mul (snd T A)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      module) hu (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hu n.left) ht) σ y hJ
  rw [val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, hn, hn, vt', vt', C.N_one, _root_.mul_one] at key
  exact mul_right_cancel key
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
