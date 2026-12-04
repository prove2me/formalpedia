-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.exists_isoVal_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:06:15.472784+00:00
-- url     : https://prove2.me/submissions/a71b96f5-7c9e-4888-af1c-72f46891196b

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_FieldBaseChange_isoVal_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {Y X₁ X₂ : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (hL₁ : L₁.IsLB) (hL₂ : L₂.IsLB) {w w' : LB.Iso (L₁.pull f₁) (L₂.pull f₂)}
    (hw : w.IsGen) (hw' : w'.IsGen) : ∃ u : Γ(Y, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) i₂ i₁,
      f₂ (r z) ∈ L₂.U i₂ → f₁ (r z) ∈ L₁.U i₁ → isoVal w' r z i₂ i₁ = gm r z ⊤ u * isoVal w r z i₂ i₁ := by
  let W : L₂.ι × L₁.ι → Y.Opens := fun p => (L₂.pull f₂).U (fun _ => p.1) ⊓ (L₁.pull f₁).U (fun _ => p.2)
  let u : ∀ p, Γ(Y, W p)ˣ := fun p => @id Γ(Y, W p)ˣ (w'.s (fun _ => p.1, fun _ => p.2)) *
    (@id Γ(Y, W p)ˣ (w.s (fun _ => p.1, fun _ => p.2)))⁻¹
  have hu : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p,
      gm r z (W p) (u p) = isoVal w' r z p.1 p.2 * (isoVal w r z p.1 p.2)⁻¹ := fun Z r z p =>
    (map_mul _ _ _).trans (congrArg _ (map_inv _ _))
  obtain ⟨s, hs⟩ := glue_unit ⊤ W (fun _ => le_top) (fun y _ => by
      obtain ⟨a, ha⟩ := exists_chart hL₂ (f₂ y)
      obtain ⟨b, hb⟩ := exists_chart hL₁ (f₁ y)
      exact Opens.mem_iSup.2 ⟨(a, b), mem_pull.2 ha, mem_pull.2 hb⟩) u (fun p q y hy => by
      rw [hu, hu, isoVal_trans hw (𝟙 Y) y (mem_pull.1 hy.1.1) (mem_pull.1 hy.2.1) (mem_pull.1 hy.1.2)
        (mem_pull.1 hy.2.2), isoVal_trans hw' (𝟙 Y) y (mem_pull.1 hy.1.1) (mem_pull.1 hy.2.1) (mem_pull.1 hy.1.2)
        (mem_pull.1 hy.2.2), ← div_eq_mul_inv, mul_div_mul_left_eq_div, div_eq_mul_inv])
  refine ⟨s, fun Z r z i₂ i₁ a₂ a₁ => ?_⟩
  have hz : r z ∈ W (i₂, i₁) := ⟨mem_pull.2 a₂, mem_pull.2 a₁⟩
  have := (gm_res r z le_top hz s).symm.trans ((congrArg (gm r z _) (hs (i₂, i₁))).trans (hu Z r z _))
  rw [this]
  exact (inv_mul_cancel_right _ _).symm
end GlobalTheory.ExpFieldCompare
