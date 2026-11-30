-- Prove2me | solution 1 for GlobalTheory.PrimNorm.isSymmetric_of_hasGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:03.93965+00:00
-- url     : https://prove2.me/submissions/84d60d33-7493-49bb-9056-c58adc02e6e6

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
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.PrimNorm
theorem _root_.solution (P : RigLB B)
    (h : HasGen P.L (K := Fin 2) ![(GrpObj.inv (X := B)).left, 𝟙 _] ![1, -1]) : P.IsSymmetric := by
  obtain ⟨t, ht⟩ := h
  have he : eSec B ≫ (GrpObj.inv (X := B)).left = 𝟙 _ ≫ eSec B := by
    rw [Category.id_comp]
    exact congrArg (fun q => q.left) (show η[B] ≫ GrpObj.inv = η[B] by simp)
  let n : B.left ⟶ B.left := (toUnit B).left ≫ eSec B
  have hn : eSec B ≫ n = eSec B := by
    rw [← Category.assoc, show eSec B ≫ (toUnit B).left = 𝟙 _ from
      congrArg (fun q => q.left) (show η[B] ≫ toUnit B = 𝟙 _ by simp), Category.id_comp]
  obtain ⟨u, hu, hv⟩ := exists_gen P.isLB (K' := Fin 2) (φ' := ![(GrpObj.inv (X := B)).left, 𝟙 _]) (ε' := ![1, -1])
    (fun V _ k => by
      have e : n ≫ (GrpObj.inv (X := B)).left = n := by rw [Category.assoc, he, Category.id_comp]
      simp [Fintype.prod_sum_type, Fin.prod_univ_succ, e])
    (LB.mulGen P.L _ _ _ _ t (LB.invGen P.L _ _ (LB.pullGen P.L _ _ t n)))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ ht (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ ht n)))
  have le : ∀ p : (PUnit → P.L.ι) × P.L.ι, (P.L.pull (GrpObj.inv (X := B)).left).U p.1 ⊓ P.L.U p.2 ≤
      LB.wchart P.L (K := Fin 2) ![(GrpObj.inv (X := B)).left, 𝟙 _] ![p.1 PUnit.unit, p.2] := fun p y hy =>
    Set.mem_iInter.2 fun k => by
      fin_cases k
      exacts [mem_pull.1 hy.1, hy.2]
  let w : LB.Iso P.L (P.L.pull (GrpObj.inv (X := B)).left) := ⟨fun p => res (le p) (u.s ![p.1 PUnit.unit, p.2])⟩
  have gwv : ∀ (Y : Scheme.{0}) (f : Y ⟶ B.left) (y : Y) (j k : P.L.ι), (GrpObj.inv (X := B)).left (f y) ∈ P.L.U j →
      f y ∈ P.L.U k → gw w f y j k = gm f y _ (u.s ![j, k]) := fun Y f y j k hj hk =>
    gm_res f y (le (fun _ => j, k)) ⟨mem_pull.2 hj, hk⟩ _
  have tr : ∀ (Y : Scheme.{0}) (f : Y ⟶ B.left) (y : Y) (j j' k k' : P.L.ι),
      (GrpObj.inv (X := B)).left (f y) ∈ P.L.U j → (GrpObj.inv (X := B)).left (f y) ∈ P.L.U j' → f y ∈ P.L.U k →
      f y ∈ P.L.U k' → gw w f y j k = gm (f ≫ (GrpObj.inv (X := B)).left) y _ (P.L.g j j') *
        (gm f y _ (P.L.g k k'))⁻¹ * gw w f y j' k' := by
    intro Y f y j j' k k' hj hj' hk hk'
    rw [gwv Y f y j k hj hk, gwv Y f y j' k' hj' hk']
    refine (gen_trans hu f y (le (fun _ => j, k) ⟨mem_pull.2 hj, hk⟩) (le (fun _ => j', k') ⟨mem_pull.2 hj', hk'⟩)).trans
      (congrArg (· * _) ?_)
    rw [trF, Fin.prod_univ_two]
    show gm (f ≫ (GrpObj.inv (X := B)).left) y (P.L.U j ⊓ P.L.U j') (P.L.g j j') ^ (1 : ℤ) *
      gm (f ≫ 𝟙 _) y (P.L.U k ⊓ P.L.U k') (P.L.g k k') ^ (-1 : ℤ) = _
    rw [Category.comp_id, zpow_one, zpow_neg, zpow_one]
  refine ⟨he, w, (isGen_iff w).2 tr, (maps_iff w _ (fun _ : PUnit => eSec B) _ P.rig P.rig (𝟙 _) _
    (rigPull_le _ _ he P.L) (fun _ => rfl)).2 ?_⟩
  intro Z r z p q hp hq
  have hi : (r ≫ eSec B) ≫ (GrpObj.inv (X := B)).left = r ≫ eSec B := by
    rw [Category.assoc, he, Category.id_comp]
  have hq' : (r ≫ eSec B) z ∈ P.L.U (q PUnit.unit) := hq PUnit.unit
  have hp₁ : (GrpObj.inv (X := B)).left ((r ≫ eSec B) z) ∈ P.L.U (p PUnit.unit) := hp PUnit.unit
  have pt : (GrpObj.inv (X := B)).left ((r ≫ eSec B) z) = (r ≫ eSec B) z := congrArg (fun g => g z) hi
  have hq₁ : (GrpObj.inv (X := B)).left ((r ≫ eSec B) z) ∈ P.L.U (q PUnit.unit) := by rw [pt]; exact hq'
  have hp' : (r ≫ eSec B) z ∈ P.L.U (p PUnit.unit) := by rw [← pt]; exact hp₁
  obtain ⟨J, hJ, eJ⟩ := exists_good P.L P.isLB z (fun _ : PUnit => r ≫ eSec B) q (fun _ _ _ => rfl) (fun _ => hq')
  have one : gw w (r ≫ eSec B) z (q PUnit.unit) (q PUnit.unit) = 1 := by
    refine (gwv Z _ z _ _ hq₁ hq').trans ((val_of u (r ≫ eSec B) z J _ (fun k => by
      fin_cases k
      · exact (congrArg J hi).trans (eJ PUnit.unit)
      · exact (congrArg J (Category.comp_id _)).trans (eJ PUnit.unit))).symm.trans ?_)
    rw [hv Z _ z J hJ, val_mul hJ, val_inv, val_pull hJ, Category.assoc, hn, mul_inv_cancel]
  rw [Category.comp_id, Fintype.prod_unique, zpow_one,
    tr Z _ z _ (q PUnit.unit) _ (q PUnit.unit) hp₁ hq₁ hq' hq', one, gm_self P.isLB _ z hq', hi, inv_one,
    _root_.mul_one, _root_.mul_one]
  refine (gen_trans P.rigGen r z (Set.mem_iInter.2 fun _ => hp') (Set.mem_iInter.2 hq)).trans (congrArg (· * _) ?_)
  rw [trF, Fintype.prod_unique, zpow_one]
end GlobalTheory.PrimNorm
