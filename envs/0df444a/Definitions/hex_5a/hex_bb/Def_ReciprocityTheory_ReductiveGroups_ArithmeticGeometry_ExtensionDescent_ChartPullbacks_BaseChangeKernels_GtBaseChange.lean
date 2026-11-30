-- Prove2me | Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:31:13.789119+00:00
-- url     : https://prove2.me/theorems/5abbda86-ebfa-550b-bdc4-f13eb97ffada
-- title:
--   Gt Base Change
-- statement:
--   Definitions and structural lemmas for Gt Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/BaseChangeKernels/GtBaseChange.lean

import Definitions.hex_1c.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_PreLe
import Definitions.hex_3d.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_TransPull
import Definitions.hex_e0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_CmapComp
import Definitions.hex_78.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_AffineSt
import Definitions.hex_e6.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_SurjOfCover
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_51.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_UnitNorm
import Definitions.hex_e2.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_UnitsEq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_a0.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_affineBCSt
import Theorems.hex_2c.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_appLE_res
import Theorems.hex_cd.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_cmap_comp
import Theorems.hex_88.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_coord_glue
import Theorems.hex_47.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_equivB
import Theorems.hex_59.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_iB_hom
import Theorems.hex_34.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_iB_isKernel
import Theorems.hex_77.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_affine
import Theorems.hex_bc.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_flat
import Theorems.hex_96.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_h
import Theorems.hex_a9.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_sq
import Theorems.hex_65.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_surj
import Theorems.hex_98.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_trans_pull
import Theorems.hex_b3.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_unit_normB
import Theorems.hex_87.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_isMonHom_of_grpPullback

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
open Semi Geo.Tor PullGtPf
attribute [local instance] SplitExt.free SplitExt.finite
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (E : SplitExt S)
lemma res_val_res {X : Scheme.{0}} {U V₁ V₂ : X.Opens} (h₁ : V₁ ≤ U) (h₂ : V₂ ≤ U) (h : V₁ ≤ V₂)
    (u : Γ(X, U)ˣ) :
    (res h₁ u).val = (X.presheaf.map (homOfLE h).op).hom (res h₂ u).val := by
  show (X.presheaf.map (homOfLE h₁).op).hom u.val =
    (X.presheaf.map (homOfLE h).op).hom ((X.presheaf.map (homOfLE h₂).op).hom u.val)
  have e : (homOfLE h₁).op = (homOfLE h₂).op ≫ (homOfLE h).op := by
    first
    | rfl
    | exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [e, Functor.map_comp]
  rfl
section Datum
variable {G : Over S} [GrpObj G] (d : E.GtDatum G)
lemma hleG (j : (pullExt f E).ChartIdx) {V : E.B.left.Opens} {V₁ : ((Over.pullback f).obj E.B).left.Opens}
    (h₁ : V₁ ≤ pullback.fst E.B.hom f ⁻¹ᵁ V) :
    (qB f d.q).left ⁻¹ᵁ V₁ ≤ pullback.fst G.hom f ⁻¹ᵁ (d.q.left ⁻¹ᵁ V) := by
  have key : ((qB f d.q).left ≫ pullback.fst E.B.hom f) ⁻¹ᵁ V
      = (pullback.fst G.hom f ≫ d.q.left) ⁻¹ᵁ V := by
    first
    | rw [qB_h]
    | exact congrArg (fun g => g ⁻¹ᵁ V) (qB_h f d.q)
  calc (qB f d.q).left ⁻¹ᵁ V₁ ≤ (qB f d.q).left ⁻¹ᵁ (pullback.fst E.B.hom f ⁻¹ᵁ V) :=
        (qB f d.q).left.preimage_mono h₁
    _ = ((qB f d.q).left ≫ pullback.fst E.B.hom f) ⁻¹ᵁ V := by
        first
        | rfl
        | exact (Scheme.preimage_comp _ _ _).symm
    _ = (pullback.fst G.hom f ≫ d.q.left) ⁻¹ᵁ V := key
    _ = pullback.fst G.hom f ⁻¹ᵁ (d.q.left ⁻¹ᵁ V) := by
        first
        | rfl
        | exact Scheme.preimage_comp _ _ _
set_option maxHeartbeats 800000 in

def datum : (pullExt f E).GtDatum ((Over.pullback f).obj G) where
  q := qB f d.q
  i := iB f E.X d.i
  q_hom := by
    haveI := d.q_hom
    exact isMonHom_of_grpPullback (isGrpPullback_pullback G f) (isGrpPullback_pullback E.B f) d.q
      (qB f d.q) (qB_h f d.q)
  i_hom := by
    haveI := d.i_hom
    exact iB_hom f E.X d.i
  q_flat := qB_flat f d.q d.q_flat
  q_surjective := qB_surj f d.q d.q_surjective
  q_affine := qB_affine f d.q d.q_affine
  isKernel := iB_isKernel f E.X d.q d.i d.isKernel
  u := uB f E d
  coord := fun j V hV h => by
    refine coord_glue (qB f d.q).left (W := (pullExt f E).chart j)
      (fun V' h' => cmap (pullExt f E).basis
        (fun k => res ((qB f d.q).left.preimage_mono h') (uB f E d j k)))
      (fun V₁ V₂ h₁ h₂ h x => cmap_comp _ _ _ _ (fun k => res_val_res _ _ _ _) x) ?_ V hV h
    intro x hx
    have hFx : pullback.fst E.B.hom f x ∈ E.chart (jj f E j) := chart_le f E j hx
    obtain ⟨V, hVa, hxV, hVle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 E.B.left.isBasis_affineOpens hFx
    refine ⟨(pullExt f E).chart j ⊓ pullback.fst E.B.hom f ⁻¹ᵁ V, inf_le_left, ⟨hx, hxV⟩,
      fun V₁ h₁ hV₁ => ?_⟩
    exact affineBCSt (qB_sq f d.q) d.q_affine hVa hV₁ (h₁.trans inf_le_right)
      (hleG f E d j (h₁.trans inf_le_right))
      (cmap E.basis (fun k => res (d.q.left.preimage_mono hVle) (d.u (jj f E j) k))) _
      (fun y => cmap_comp _ _ _ _ (fun k => appLE_res _ _ _ _ _ _) y) (d.coord (jj f E j) V hVa hVle)
  trans := fun j j' k => trans_pull (pullback.fst G.hom f) d.q.left (qB f d.q).left
    (pullback.fst E.B.hom f) (qB_h f d.q) (E.O (E.basis k)).L (j k PUnit.unit) (j' k PUnit.unit)
    (E.chart_le (jj f E j) k) (E.chart_le (jj f E j') k) ((pullExt f E).chart_le j k)
    ((pullExt f E).chart_le j' k) (d.u (jj f E j) k) (d.u (jj f E j') k)
    (d.trans (jj f E j) (jj f E j') k) (pre_le f E d j) (pre_le f E d j')
  act_le := actB_le f E d
  equiv := equivB f E d
  unit_norm := unit_normB f E d
end Datum
end ReciprocityTheory.ChartRestriction.G.Out.GtBCPf


