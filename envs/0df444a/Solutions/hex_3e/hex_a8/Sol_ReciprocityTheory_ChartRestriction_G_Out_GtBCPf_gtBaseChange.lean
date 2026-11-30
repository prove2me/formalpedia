-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.GtBCPf.gtBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:51:37.34384+00:00
-- url     : https://prove2.me/submissions/ec0fb3a1-ca98-4c07-9788-742fdd4708e7

import Definitions.hex_1c.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_PreLe
import Definitions.hex_3d.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_TransPull
import Definitions.hex_e0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_CmapComp
import Definitions.hex_78.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_AffineSt
import Definitions.hex_e6.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_SurjOfCover
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_51.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_UnitNorm
import Definitions.hex_e2.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_UnitsEq
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ea.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_mB_F
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
open Semi Geo.Tor PullGtPf
attribute [local instance] SplitExt.free SplitExt.finite
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (E : SplitExt S)
section Datum
variable {G : Over S} [GrpObj G] (d : E.GtDatum G)
end Datum
private lemma res_res_lemma {X : Scheme.{0}} {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V)
    (u : Γ(X, U)ˣ) : res h' (res h u) = res (h'.trans h) u := by
  ext
  exact (res_val_res (h'.trans h) h h' u).symm
private lemma gen_div_self_lemma_2 {X : Scheme.{0}} (M : LB X) (hM : M.IsLB) :
    ∃ t : LB.Gen (LB.div M M), t.IsGen := by
  refine ⟨⟨fun p => M.g p.1 p.2⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩
  try dsimp only [LB.div]
  have e1 := congrArg (res (show M.U a ⊓ M.U b ⊓ (M.U c ⊓ M.U d) ≤ M.U a ⊓ M.U c ⊓ M.U d from
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right))) (hM.cocycle a c d)
  have e2 := congrArg (res (show M.U a ⊓ M.U b ⊓ (M.U c ⊓ M.U d) ≤ M.U a ⊓ M.U b ⊓ M.U d from
    le_inf inf_le_left (inf_le_right.trans inf_le_right))) (hM.cocycle a b d)
  simp only [map_mul, res_res_lemma] at e1 e2
  have e3 := eq_mul_inv_of_mul_eq e2
  rw [← e1] at e3
  exact e3.trans (mul_right_comm _ _ _)
end ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
open Semi Geo.Tor PullGtPf
attribute [local instance] SplitExt.free SplitExt.finite
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (E : SplitExt S)
namespace ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
theorem _root_.solution : GtBaseChangeSt := by
  intro S S' f E G _ hG
  obtain ⟨d⟩ := hG
  refine ⟨pullExt f E, AddEquiv.refl _, Iso.refl _, ?_, fun χ => ?_, Nonempty.intro (datum f E d)⟩
  · first
    | exact (inferInstance : IsMonHom (𝟙 ((Over.pullback f).obj E.B)))
    | (rw [Iso.refl_hom]; infer_instance)
    | (constructor <;> simp <;> rfl)
  · show ∃ w : LB.Iso ((E.O χ).L.pull (𝟙 (pullback E.B.hom f) ≫ pullback.fst E.B.hom f))
        ((E.O χ).L.pull (mB f E).F), w.IsGen
    rw [mB_F, Category.id_comp]
    exact gen_div_self_lemma_2 _ (LB.isLB_pull (E.O χ).isLB _)
end ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
