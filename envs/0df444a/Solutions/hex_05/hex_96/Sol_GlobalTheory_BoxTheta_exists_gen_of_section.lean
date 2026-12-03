-- Prove2me | solution 1 for GlobalTheory.BoxTheta.exists_gen_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:33.61058+00:00
-- url     : https://prove2.me/submissions/5d83210d-e0ec-4ef4-a005-e7d7c60d1f90

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxTheta
variable {X X' Y Y' Z : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.BoxTheta
theorem _root_.solution (N : LB Y) (f : Y' ⟶ Y) (g : Y ⟶ Y') (hg : g ≫ f = 𝟙 Y) (c : LB.Gen (N.pull f))
    (hc : c.IsGen) : ∃ t : LB.Gen N, t.IsGen := by
  have le : ∀ i, N.U i ≤ g ⁻¹ᵁ (N.pull f).U (fun _ => i) := fun i y hy =>
    mem_pull.2 ((congrArg (fun q => q y ∈ N.U i) hg).mpr hy)
  refine ⟨⟨fun i => res (le i) (pullU g _ (c.s fun _ => i))⟩, fun i i' => unit_ext fun y hy => ?_⟩
  have e := gen_trans (L := N) (φ := fun _ : PUnit.{1} => f) (ε := fun _ => 1) hc g y (le i hy.1) (le i' hy.2)
  rw [trF, Fintype.prod_unique, zpow_one, hg] at e
  refine ((gm_res (𝟙 Y) y _ hy _).trans (gm_rp₁ g y _ _ (le i) hy.1 _)).trans (e.trans (Eq.symm ?_))
  exact (map_mul _ _ _).trans (congrArg₂ (· * ·) rfl ((gm_res (𝟙 Y) y _ hy _).trans (gm_rp₁ g y _ _ (le i') hy.2 _)))
end GlobalTheory.BoxTheta
