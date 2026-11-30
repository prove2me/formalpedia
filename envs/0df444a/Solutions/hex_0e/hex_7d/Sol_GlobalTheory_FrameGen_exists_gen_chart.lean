-- Prove2me | solution 1 for GlobalTheory.FrameGen.exists_gen_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:11:16.962776+00:00
-- url     : https://prove2.me/submissions/cb66d7a8-4be5-43a0-aad0-a50df7ba8dff

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
namespace GlobalTheory.FrameGen
theorem _root_.solution {A : LB Z} (hA : A.IsLB) {Y : Scheme.{0}} (y : Y ⟶ Z) (i : A.ι) (hy : ∀ t, y t ∈ A.U i)
    (u : Γ(Y, ⊤)ˣ) : ∃ e : LB.Gen (A.pull y), e.IsGen ∧ ∀ (Y' : Scheme.{0}) (r : Y' ⟶ Y) (z : Y') (J), Good A z J →
      val (L := A) (φ := fun _ : PUnit => y) (ε := fun _ => 1) e r z J =
        gm (r ≫ y) z _ (A.g (J (r ≫ y)) i) * gm r z ⊤ u := by
  have le : ∀ j : PUnit → A.ι, LB.wchart A (fun _ : PUnit => y) j ≤ y ⁻¹ᵁ (A.U (j PUnit.unit) ⊓ A.U i) :=
    fun j t ht => ⟨Set.mem_iInter.1 ht PUnit.unit, hy t⟩
  have v : ∀ (j : PUnit → A.ι) (Y' : Scheme.{0}) (r : Y' ⟶ Y) (z : Y'), r z ∈ LB.wchart A (fun _ : PUnit => y) j →
      gm r z _ (res (le j) (pullU y _ (A.g (j PUnit.unit) i)) * res le_top u) =
        gm (r ≫ y) z _ (A.g (j PUnit.unit) i) * gm r z ⊤ u := fun j Y' r z hz => by
    rw [map_mul, gm_res r z _ hz, gm_res r z _ hz, gm_pull r y z (A.U (j PUnit.unit) ⊓ A.U i) (le j hz)]
  refine ⟨⟨fun j => res (le j) (pullU y _ (A.g (j PUnit.unit) i)) * res le_top u⟩, fun j j' => unit_ext fun t ht => ?_,
    fun Y' r z J hJ => v _ Y' r z (hJ.mem (fun _ : PUnit => y) r)⟩
  refine ((gm_res (𝟙 _) t _ ht _).trans (v j _ _ t ht.1)).trans (Eq.trans ?_ ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (gm_linComb A _ _ (𝟙 _) t j j' ht.1 ht.2) ((gm_res (𝟙 _) t _ ht _).trans (v j' _ _ t ht.2)))).symm)
  rw [Fintype.prod_unique, zpow_one, ← _root_.mul_assoc, gm_cocycle hA (𝟙 _ ≫ y) t (i := j PUnit.unit) (j := j' PUnit.unit)
    (Set.mem_iInter.1 ht.1 PUnit.unit) (Set.mem_iInter.1 ht.2 PUnit.unit) (hy t)]
end GlobalTheory.FrameGen
