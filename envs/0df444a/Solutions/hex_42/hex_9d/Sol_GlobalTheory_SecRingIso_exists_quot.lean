-- Prove2me | solution 1 for GlobalTheory.SecRingIso.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:27:04.556806+00:00
-- url     : https://prove2.me/submissions/e95ee7f2-b8e1-4460-b634-a8d7fc85304e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_af.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sec_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SecRingIso
theorem _root_.solution {M : LB X} (t u : M.Sec) (W : X.Opens) (hW : W ≤ nonzeroLocus u) :
    ∃ f : Γ(X, W), ∀ (x : X) (j : M.ι), x ∈ W → x ∈ M.U j →
      gs (𝟙 X) x _ (t.f j) = gs (𝟙 X) x _ (u.f j) * gs (𝟙 X) x W f := by
  have hu : ∀ j, IsUnit (resG X (inf_le_right : W ⊓ M.U j ≤ M.U j) (u.f j)) := fun j =>
    X.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      have := (mem_nonzeroLocus_iff_isUnit u hy.2).1 (hW hy.1)
      rw [← gs_res (𝟙 X) y (inf_le_right : W ⊓ M.U j ≤ M.U j) hy, gs_eq _ y _ hy] at this
      exact this
  obtain ⟨v, hv⟩ : ∃ v : ∀ j, Γ(X, W ⊓ M.U j), ∀ (y : X) j, y ∈ W ⊓ M.U j →
      gs (𝟙 X) y _ (t.f j) = gs (𝟙 X) y _ (u.f j) * gs (𝟙 X) y _ (v j) :=
    ⟨fun j => ((hu j).unit⁻¹).val * resG X inf_le_right (t.f j), fun y j hy => by
      rw [← gs_res (𝟙 X) y (inf_le_right : W ⊓ M.U j ≤ M.U j) hy (u.f j), ← gs_mul _ y _ hy]
      refine (gs_res (𝟙 X) y (inf_le_right : W ⊓ M.U j ≤ M.U j) hy (t.f j)).symm.trans (congrArg _ ?_)
      rw [← _root_.mul_assoc, (hu j).mul_val_inv, _root_.one_mul]⟩
  obtain ⟨c, hc, -⟩ := DVR.sec_glue W (fun j => W ⊓ M.U j) (fun _ => inf_le_left) (fun y hy => by
      obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus (hW hy)
      exact Opens.mem_iSup.2 ⟨j, hy, hj⟩) v (fun a b => fn_ext fun y hy => by
      rw [gs_res _ y _ hy, gs_res _ y _ hy]
      have e₁ := hv y a hy.1
      have u₁ := (mem_nonzeroLocus_iff_isUnit u hy.1.2).1 (hW hy.1.1)
      rw [gs_compat t (𝟙 X) y hy.1.2 hy.2.2, hv y b hy.2, ← _root_.mul_assoc,
        ← gs_compat u (𝟙 X) y hy.1.2 hy.2.2] at e₁
      exact (u₁.mul_left_cancel e₁).symm)
  refine ⟨c, fun y j hW hj => (hv y j ⟨hW, hj⟩).trans (congrArg _ ?_)⟩
  exact (congrArg (gs (𝟙 X) y _) (hc j)).symm.trans (gs_res (𝟙 X) y inf_le_left ⟨hW, hj⟩ c)
end GlobalTheory.SecRingIso
