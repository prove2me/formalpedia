-- Prove2me | solution 1 for GlobalTheory.ZV.SegreSquare.lbIso_of_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:45:40.704888+00:00
-- url     : https://prove2.me/submissions/18932e37-d02a-4526-abca-d45a841ae12f

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
import Theorems.hex_40.hex_3d.Thm_GlobalTheory_ZV_SegreSquare_isUnit_of_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}
namespace GlobalTheory.ZV.SegreSquare
theorem _root_.solution {A B : LB Y} (a : τ → A.Sec) (b : τ → B.Sec) (hc : ⨆ i, Out.nonzeroLocus (a i) = ⊤)
    (h : ∀ (y : Y) (l : A.ι) (m : B.ι), y ∈ A.U l → y ∈ B.U m → ∃ u : (Y.presheaf.stalk y)ˣ,
      ∀ i, gs (𝟙 Y) y _ ((b i).f m) = u * gs (𝟙 Y) y _ ((a i).f l)) : LBIso A B := by
  have pt : ∀ y : Y, ∃ i, y ∈ Out.nonzeroLocus (a i) := fun y =>
    TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ i, Out.nonzeroLocus (a i) by rw [hc]; trivial)
  have key : ∀ (m : B.ι) (l : A.ι), ∃ w : Γ(Y, B.U m ⊓ A.U l)ˣ, ∀ y ∈ B.U m ⊓ A.U l, ∀ i,
      gs (𝟙 Y) y _ ((b i).f m) = (gm (𝟙 Y) y _ w).val * gs (𝟙 Y) y _ ((a i).f l) := by
    intro m l
    let W : τ → Y.Opens := fun i => B.U m ⊓ A.U l ⊓ Out.nonzeroLocus (a i)
    have lA : ∀ i, W i ≤ A.U l := fun i => inf_le_left.trans inf_le_right
    have lB : ∀ i, W i ≤ B.U m := fun i => inf_le_left.trans inf_le_left
    have ua : ∀ i, IsUnit (resG Y (lA i) ((a i).f l)) := fun i =>
      Y.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy =>
        (congrArg IsUnit ((gs_eq (𝟙 _) y _ hy _).symm.trans (gs_res (𝟙 Y) y (lA i) hy _))).mpr
          (isUnit_of_mem (a i) (𝟙 Y) y hy.2 hy.1.2)
    have ub : ∀ i, IsUnit (resG Y (lB i) ((b i).f m)) := fun i =>
      Y.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy =>
        (congrArg IsUnit ((gs_eq (𝟙 _) y _ hy _).symm.trans (gs_res (𝟙 Y) y (lB i) hy _))).mpr (by
          obtain ⟨u, hu⟩ := h y l m hy.1.2 hy.1.1
          rw [hu]
          exact u.isUnit.mul (isUnit_of_mem (a i) (𝟙 Y) y hy.2 hy.1.2))
    have val : ∀ i y (hy : y ∈ W i) (u : (Y.presheaf.stalk y)ˣ),
        (∀ i, gs (𝟙 Y) y _ ((b i).f m) = u * gs (𝟙 Y) y _ ((a i).f l)) →
        gm (𝟙 Y) y (W i) ((ub i).unit * (ua i).unit⁻¹) = u := fun i y hy u hu => by
      rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]
      apply Units.ext
      rw [Units.val_mul, ← gs_unit _ y _ hy, ← gs_unit _ y _ hy, IsUnit.unit_spec, IsUnit.unit_spec,
        gs_res (𝟙 Y) y (lA i) hy, gs_res (𝟙 Y) y (lB i) hy, hu]
    obtain ⟨w, hw⟩ := glue_unit (B.U m ⊓ A.U l) W (fun _ => inf_le_left) (fun y hy => by
      obtain ⟨i, hi⟩ := pt y
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hy, hi⟩) (fun i => (ub i).unit * (ua i).unit⁻¹) (fun i j y hy => by
      obtain ⟨u, hu⟩ := h y l m hy.1.1.2 hy.1.1.1
      rw [val i y hy.1 u hu, val j y hy.2 u hu])
    refine ⟨w, fun y hy i => ?_⟩
    obtain ⟨u, hu⟩ := h y l m hy.2 hy.1
    obtain ⟨k, hk⟩ := pt y
    have hy' : y ∈ W k := ⟨hy, hk⟩
    rw [← gm_res (𝟙 Y) y (inf_le_left : W k ≤ _) hy', hw, val k y hy' u hu, hu]
  choose w hw using key
  refine ⟨⟨fun p => w p.1 p.2⟩, fun p q => unit_ext fun y hy => ?_⟩
  refine ((gm_res _ y _ hy _).trans ?_).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_div A B (𝟙 Y) y p q hy)
    (gm_res _ y _ hy _))).symm
  obtain ⟨i, hi⟩ := pt y
  have e₁ := hw p.1 p.2 y hy.1 i
  have e₂ := hw q.1 q.2 y hy.2 i
  rw [gs_sec (b i) (𝟙 Y) y hy.1.1 hy.2.1, gs_sec (a i) (𝟙 Y) y hy.1.2 hy.2.2, e₂, ← mul_assoc, ← mul_assoc] at e₁
  have e₃ := (isUnit_of_mem (a i) (𝟙 Y) y hi hy.2.2).mul_right_cancel e₁
  rw [← Units.val_mul, ← Units.val_mul, Units.val_inj] at e₃
  rw [mul_right_comm]
  exact eq_mul_inv_of_mul_eq e₃.symm
end GlobalTheory.ZV.SegreSquare
