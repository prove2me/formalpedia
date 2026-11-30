-- Prove2me | solution 1 for GlobalTheory.GoodPoint.exists_frame_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:51:13.220471+00:00
-- url     : https://prove2.me/submissions/abf843ad-b334-439d-ae1c-59a1210d658c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_44.hex_79.Thm_GlobalTheory_GoodPoint_ptSecT_snd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {Z : Scheme.{0}}
namespace GlobalTheory.GoodPoint
theorem _root_.solution [Subsingleton T.left] {k : ℤ} (s : LB.Sec (LPow A L k T)) (x : T ⟶ A)
    {z : T.left} {J : (T.left ⟶ A.left) → L.ι} (hJ : Good L z J) (h : IsUnit (powVal s (ptSecT A x).left z J)) :
    ∃ τ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => x.left) (fun _ => k)),
      τ.IsGen ∧ IsValueAt A L k s x τ 1 := by
  have e : (ptSecT A x).left ≫ (snd T A).left = x.left := by rw [← Over.comp_left, ptSecT_snd]
  let f : ∀ j : Fin 1 → L.ι, Γ(T.left, LB.wchart L (fun _ : Fin 1 => x.left) j) := fun j =>
    (T.left.presheaf.map (homOfLE (val_le A L x j)).op).hom (((ptSecT A x).left.app _).hom (s.f j))
  have v : ∀ j y, y ∈ LB.wchart L (fun _ : Fin 1 => x.left) j → gs (𝟙 T.left) y _ (f j) =
      gs (ptSecT A x).left y (LB.wchart L (fun _ : Fin 1 => (snd T A).left) j) (s.f j) := fun j y hy =>
    ((gs_res (𝟙 T.left) y (val_le A L x j) hy _).trans (gs_pull (𝟙 T.left) (ptSecT A x).left y
      (LB.wchart L (fun _ : Fin 1 => (snd T A).left) j) (val_le A L x j hy) _)).trans (by rw [Category.id_comp])
  have hu : ∀ j, IsUnit (f j) := fun j => T.left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    obtain rfl : y = z := Subsingleton.elim (α := T.left) _ _
    have e₁ := (v j y hy).trans (sec_trans (L := L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => k) s
      (ptSecT A x).left y (val_le A L x j hy) (hJ.mem _ _))
    exact (congrArg IsUnit ((gs_eq (𝟙 T.left) y _ hy _).symm.trans e₁)).mpr ((Units.isUnit _).mul h)
  refine ⟨⟨fun j => (hu j).unit⟩, fun j j' => Units.ext (fn_ext fun y hy => ?_), fun j => ?_⟩
  · refine ((gs_res _ y _ hy _).trans (v j y hy.1)).trans (Eq.trans ?_ ((gs_mul _ y _ hy _ _).trans
      (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans
        (congrArg Units.val (gm_linComb L _ _ (𝟙 T.left) y j j' hy.1 hy.2)))
        ((gs_res _ y _ hy _).trans (v j' y hy.2)))).symm)
    refine (sec_trans (L := L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => k) s
      (ptSecT A x).left y (val_le A L x j hy.1) (val_le A L x j' hy.2)).trans ?_
    simp only [trF, e, Category.id_comp]
  · rw [map_one, _root_.one_mul]; rfl
end GlobalTheory.GoodPoint
