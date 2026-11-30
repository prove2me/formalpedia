-- Prove2me | solution 1 for GlobalTheory.PrimNorm.exists_normalised_bundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:42.678762+00:00
-- url     : https://prove2.me/submissions/034a2221-e83c-4a68-b914-950ecfa07e6e

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Theorems.hex_39.hex_76.Thm_GlobalTheory_PrimNorm_hasGen_nested
import Theorems.hex_15.hex_ca.Thm_GlobalTheory_PrimNorm_lbIso_nested
import Theorems.hex_ae.hex_d6.Thm_P2M_GlobalTheory_PrimNorm_diff__inv_inv_11404b858906
import Theorems.hex_5b.hex_51.Thm_P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
import Theorems.hex_10.hex_e9.Thm_P2M_GlobalTheory_PrimNorm_diff__quadratic_456830c5cb30
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_PrimNorm_prod_square_id
import Theorems.hex_24.hex_91.Thm_GlobalTheory_PrimNorm_isSymmetric_of_hasGen
import Theorems.hex_12.hex_90.Thm_P2M_GlobalTheory_PrimNorm_diff__ptCls_d2e2402d09ba
import Theorems.hex_bb.hex_b5.Thm_P2M_GlobalTheory_PrimNorm_diff__ptCls_adj_af9daa558722
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_PrimNorm_normCls_left
import Theorems.hex_c6.hex_5d.Thm_GlobalTheory_AbLaw_Cube_exists_normalised
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNorm
open GlobalTheory.MulPull
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {M : LB B.left}
namespace GlobalTheory.PrimNorm
theorem _root_.solution (hG : Out.GlobalFnsSt) (hB : IsAbelianScheme B) (hM : M.IsLB)
    (hT : ∃ t : LB.Gen (Theta B M), t.IsGen) (w w' : B ⟶ B) [IsMonHom w] [IsMonHom w'] (hw : w * w' = 𝟙 B)
    (ha : LBIso (cubeLB B ![fst B B ≫ w, snd B B] M) (cubeLB B ![fst B B, snd B B ≫ w'] M)) :
    ∃ (P : RigLB B) (_ : CubicalStr B P), P.L = cubeLB B ![𝟙 B, w] M ∧ P.IsSymmetric ∧
      ∀ (T : Over S) (x y : T ⟶ B), LBIso (cubeLB B ![x, y] P.L) (cubeLB B ![x, y] M) := by
  have hc := fun T : Over S => diff₃_ptCls (T := T) hM hT
  have hq : ∀ T : Over S, (fun x : T ⟶ B => normCls M w x.left) =
      fun x => diff₂ (ptCls M T) x (postHom w T x) := fun T => funext fun x => normCls_left w x
  have hs : ∀ (T : Over S) (y : T ⟶ B), postHom w T y * postHom w' T y = y := fun T y =>
    (MonObj.comp_mul y w w').symm.trans (by rw [hw, Category.comp_id])
  have hadj : ∀ (T : Over S) (x y : T ⟶ B),
      diff₂ (ptCls M T) (postHom w T x) y = diff₂ (ptCls M T) x (postHom w' T y) := fun T x y =>
    diff₂_ptCls_adj hM ha x y
  have hL : (cubeLB B ![𝟙 B, w] M).IsLB := DVR.linComb_isLB _ hM _ _
  obtain ⟨rig, hrig⟩ : HasGen (cubeLB B ![𝟙 B, w] M) (K := PUnit) (fun _ => eSec B) (fun _ => 1) := by
    refine hasGen_nested hM _ _ _ _ ?_
    rw [Fintype.prod_unique, zpow_one]
    refine (normCls_left w η[B]).trans ?_
    have e : η[B] = (1 : 𝟙_ (Over S) ⟶ B) := by simp [Hom.one_def]
    rw [e, MonObj.one_comp]
    simp [diff₂]
  let P : RigLB B := ⟨_, rig, hL, hrig⟩
  obtain ⟨t, ht⟩ : HasGen (cubeLB B ![𝟙 B, w] M) (thφ B (x3 B)) thε := by
    refine hasGen_nested hM _ _ _ _ ((GlobalTheory.AbLaw.Cube.prod_theta (normCls M w)).trans
      ((prod_cub _ _ _ (normCls M w)).trans ?_))
    have := diff₃_quadratic (hc (G3 B)) _ _ (hs _) (hadj _) (x3 B 0) (x3 B 1) (x3 B 2)
    rw [← hq] at this
    exact this
  obtain ⟨t', ht', hn⟩ := GlobalTheory.AbLaw.Cube.exists_normalised hL t ht
  refine ⟨P, GlobalTheory.AbLaw.Cube.cubicalOfNormalised hG hB P t' ht' hn, rfl, isSymmetric_of_hasGen P ?_, fun T x y => ?_⟩
  · refine hasGen_nested hM _ _ _ _ ?_
    rw [Fin.prod_univ_two]
    show normCls M w (GrpObj.inv (X := B)).left ^ (1 : ℤ) * normCls M w (𝟙 B : B ⟶ B).left ^ (-1 : ℤ) = 1
    have e : GrpObj.inv (X := B) = (𝟙 B)⁻¹ := by simp [Hom.inv_def]
    have e' : (𝟙 B)⁻¹ ≫ w = (𝟙 B ≫ w)⁻¹ := map_inv (postHom w B) _
    rw [normCls_left, normCls_left, e, e', diff₂_inv_inv (hc B), zpow_neg, mul_inv_cancel]
  · refine lbIso_nested hM _ _ _ _ _ _ ((prod_square_id x y (normCls M w)).trans
      (Eq.trans ?_ (prod_square_id x y (cls M)).symm))
    rw [hq]
    exact diff₂_quadratic (hc T) _ _ (hs _) (hadj _) x y
end GlobalTheory.PrimNorm
