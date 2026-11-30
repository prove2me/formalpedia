-- Prove2me | solution 1 for GlobalTheory.FrameLift.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:30.749513+00:00
-- url     : https://prove2.me/submissions/094f84e8-ee2e-4abf-acd6-38dcb5e7176d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_FrameLift_mem_ch
import Theorems.hex_8e.hex_75.Thm_GlobalTheory_FrameLift_sv_trans
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
namespace GlobalTheory.FrameLift
theorem _root_.solution {L : LB A} {L' : LB A₂} (hL : L.IsLB) (hL' : L'.IsLB) {q : Y ⟶ A} {q' : Y' ⟶ A₂} (h : Y' ⟶ Y)
    (c : ∀ (i : L.ι) (j : L'.ι), Γ(Y', ch L' q' j ⊓ h ⁻¹ᵁ ch L q i)ˣ)
    (hc : ∀ (y : Y') i i' j j', q (h y) ∈ L.U i → q (h y) ∈ L.U i' → q' y ∈ L'.U j → q' y ∈ L'.U j' →
      gm (𝟙 Y') y _ (c i j) * gm (h ≫ q) y (L.U i ⊓ L.U i') (L.g i i') =
        gm q' y (L'.U j ⊓ L'.U j') (L'.g j j') * gm (𝟙 Y') y _ (c i' j'))
    (s : LB.Sec (LOne L q)) : ∃ s' : LB.Sec (LOne L' q'), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) i j,
      q (h (r z)) ∈ L.U i → q' (r z) ∈ L'.U j → sv s' r z j = (gm r z _ (c i j)).val * sv s (r ≫ h) z i := by
  have key : ∀ (y : Y') i i' j j', q (h y) ∈ L.U i → q (h y) ∈ L.U i' → q' y ∈ L'.U j → q' y ∈ L'.U j' →
      (gm (𝟙 Y') y _ (c i j)).val * sv s (𝟙 Y' ≫ h) y i =
        (gm q' y (L'.U j ⊓ L'.U j') (L'.g j j')).val * ((gm (𝟙 Y') y _ (c i' j')).val * sv s (𝟙 Y' ≫ h) y i') := by
    intro y i i' j j' hi hi' hj hj'
    rw [Category.id_comp, sv_trans s h y hi hi', ← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul,
      ← Units.val_mul, hc y i i' j j' hi hi' hj hj']
  have glue : ∀ j : L'.ι, ∃ a : Γ(Y', ch L' q' j), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) i,
      q (h (r z)) ∈ L.U i → q' (r z) ∈ L'.U j → gs r z _ a = (gm r z _ (c i j)).val * sv s (r ≫ h) z i := by
    intro j
    obtain ⟨u, hu⟩ : ∃ u : ∀ i, Γ(Y', ch L' q' j ⊓ h ⁻¹ᵁ ch L q i), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) i,
        r z ∈ ch L' q' j ⊓ h ⁻¹ᵁ ch L q i → gs r z _ (u i) = (gm r z _ (c i j)).val * sv s (r ≫ h) z i :=
      ⟨fun i => (c i j).val * (h.appLE (ch L q i) (ch L' q' j ⊓ h ⁻¹ᵁ ch L q i) inf_le_right).hom (s.f fun _ => i), fun Z r z i hz =>
        (gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) (gs_unit r z _ hz _) (gs_appLE h _ _ _ r z hz _))⟩
    obtain ⟨a, ha, -⟩ := Y'.sheaf.existsUnique_gluing' (fun i => ch L' q' j ⊓ h ⁻¹ᵁ ch L q i) (ch L' q' j)
      (fun i => homOfLE inf_le_left) (fun y hy => by
        obtain ⟨i, hi⟩ := exists_chart hL (q (h y))
        exact Opens.mem_iSup.2 ⟨i, hy, mem_ch.2 hi⟩) u
      (fun i i' => fn_ext (V := (ch L' q' j ⊓ h ⁻¹ᵁ ch L q i) ⊓ (ch L' q' j ⊓ h ⁻¹ᵁ ch L q i')) fun y hy => by
        refine (gs_res (𝟙 Y') y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 Y') y inf_le_right hy _).symm)
        rw [hu _ _ y i hy.1, hu _ _ y i' hy.2, key y i i' j j (mem_ch.1 hy.1.2) (mem_ch.1 hy.2.2) (mem_ch.1 hy.1.1)
          (mem_ch.1 hy.1.1), gm_self hL' q' y (mem_ch.1 hy.1.1), Units.val_one, _root_.one_mul])
    refine ⟨a, fun Z r z i h₁ h₂ => ?_⟩
    have hz : r z ∈ ch L' q' j ⊓ h ⁻¹ᵁ ch L q i := ⟨mem_ch.2 h₂, mem_ch.2 h₁⟩
    exact (gs_res r z inf_le_left hz a).symm.trans ((congrArg (gs r z _) (ha i)).trans (hu Z r z i hz))
  choose a ha using glue
  have le : ∀ j : Fin 1 → L'.ι, (LOne L' q').U j ≤ ch L' q' (j 0) := fun j y hy => mem_ch.2 (Set.mem_iInter.1 hy 0)
  refine ⟨⟨fun j => resG Y' (le j) (a (j 0)), fun j j' => fn_ext fun y hy => ?_⟩, fun Z r z i j h₁ h₂ => ?_⟩
  · obtain ⟨i, hi⟩ := exists_chart hL (q (h y))
    have hj : q' y ∈ L'.U (j 0) := mem_ch.1 (le j hy.1)
    have hj' : q' y ∈ L'.U (j' 0) := mem_ch.1 (le j' hy.2)
    refine ((gs_res _ y _ hy _).trans ((gs_res _ y _ hy.1 _).trans (ha _ _ _ y i hi hj))).trans
      ((key y i i _ _ hi hi hj hj').trans (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·)
        ((gs_unit _ y _ hy _).trans (congrArg Units.val ((gm_linComb L' _ _ (𝟙 Y') y j j' hy.1 hy.2).trans ?_)))
        ((gs_res _ y _ hy _).trans ((gs_res _ y _ hy.2 _).trans (ha _ _ _ y i hi hj')))))))
    rw [Fintype.prod_unique, zpow_one, Category.id_comp]
    rfl
  · exact (gs_res r z (le fun _ => j) (mem_ch.2 h₂) _).trans (ha j Z r z i h₁ h₂)
end GlobalTheory.FrameLift
