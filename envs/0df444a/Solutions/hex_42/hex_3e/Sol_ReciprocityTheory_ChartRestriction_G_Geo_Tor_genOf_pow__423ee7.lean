-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.genOf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:38:49.596055+00:00
-- url     : https://prove2.me/submissions/c41bf775-114c-4941-a3d6-575f6aad12dc

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_80.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_one
import Theorems.hex_41.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pow
import Theorems.hex_10.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_cub
import Theorems.hex_38.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_rig
import Theorems.hex_f4.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_sym
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul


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
include c
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hs : L.IsSymmetric) (y : T ⟶ A) (n : ℕ) : GenOf L.L fun _ _ h => h y.left ^ (n ^ 2) * (h (y ^ n).left)⁻¹ := by
  have R := genOf_rig (L := L) T
  have S0 := genOf_sym hs y
  have E : GenOf L.L fun _ _ h => h y.left * h y.left *
      (h (y * y).left * (h y.left)⁻¹ * (h y.left)⁻¹ * h (1 : T ⟶ A).left)⁻¹ := by
    refine (((genOf_cub c y y⁻¹ y).mul S0.inv).mul (R.pow 2)).congr fun U _ h => ?_
    simp only [mul_inv_cancel, inv_mul_cancel, _root_.one_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one, nsmul_add, smul_neg, add_nsmul, one_nsmul]
    abel!
  have C : ∀ k : ℕ, GenOf L.L fun _ _ h => h (y ^ k * y).left * (h (y ^ k).left)⁻¹ * (h y.left)⁻¹ *
      h (1 : T ⟶ A).left * (h (y * y).left * (h y.left)⁻¹ * (h y.left)⁻¹ * h (1 : T ⟶ A).left)⁻¹ ^ k := by
    intro k
    induction k with
    | zero =>
      refine genOf_one.congr fun U _ h => ?_
      simp only [pow_zero, _root_.one_mul, _root_.mul_one]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_one]
      abel!
    | succ k ih =>
      refine ((genOf_cub c (y ^ k) y y).mul ih).congr fun U _ h => ?_
      rw [pow_succ y k]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one, nsmul_add, smul_neg, add_nsmul, one_nsmul]
      abel!
  induction n with
  | zero => exact R.inv.congr fun U _ h => by simp
  | succ n ih =>
    have C := C n
    refine (((ih.mul C.inv).mul (E.pow n)).mul R).congr fun U _ h => ?_
    rw [pow_succ y n, show (n + 1) ^ 2 = n ^ 2 + n + n + 1 by ring]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one, nsmul_add, smul_neg, add_nsmul, one_nsmul]
    abel!
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
