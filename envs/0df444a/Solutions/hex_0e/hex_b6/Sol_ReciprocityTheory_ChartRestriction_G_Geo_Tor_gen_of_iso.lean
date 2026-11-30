-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:43.875232+00:00
-- url     : https://prove2.me/submissions/03af644c-f094-487b-b69a-8676d5d24e7c

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {Y : Scheme.{0}} {F : X ⟶ X} {w : LB.Iso L (L.pull F)} (hw : PGen w) (h : Y ⟶ X) :
    ∃ t : LB.Gen (LB.LinComb L (K := Fin 2) ![h ≫ F, h] ![1, -1]), t.IsGen := by
  have le : ∀ j : Fin 2 → L.ι, LB.wchart L ![h ≫ F, h] j ≤ h ⁻¹ᵁ ((L.pull F).U (fun _ => j 0) ⊓ L.U (j 1)) := fun j y hy =>
    ⟨mem_pull.2 (Set.mem_iInter.1 hy 0), Set.mem_iInter.1 hy 1⟩
  have v : ∀ (y : Y) (j : Fin 2 → L.ι), y ∈ LB.wchart L ![h ≫ F, h] j → gm (𝟙 Y) y (LB.wchart L ![h ≫ F, h] j)
      (res (le j) (pullU h _ (w.s (fun _ => j 0, j 1)))) = gw w h y (j 0) (j 1) := fun y j hy => gm_rp₁ h y _ _ (le j) hy _
  refine ⟨⟨fun j => res (le j) (pullU h _ (w.s (fun _ => j 0, j 1)))⟩, isGen_of_gm _ fun y j j' hj hj' => ?_⟩
  refine (v y j hj).trans ((hw _ h y _ _ _ _ (Set.mem_iInter.1 hj 0) (Set.mem_iInter.1 hj' 0) (Set.mem_iInter.1 hj 1)
    (Set.mem_iInter.1 hj' 1)).trans (congrArg₂ (· * ·) ?_ (v y j' hj').symm))
  rw [trF, Fin.prod_univ_two]
  simp only [Category.id_comp, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
