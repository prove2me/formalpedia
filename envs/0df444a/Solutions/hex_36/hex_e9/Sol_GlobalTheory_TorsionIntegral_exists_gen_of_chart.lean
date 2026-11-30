-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.exists_gen_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:13.089048+00:00
-- url     : https://prove2.me/submissions/a3f3ca00-49dc-42a3-8f56-b8d5d9f62474

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionIntegral
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution (hL : L.IsLB) (ψ : K → (Y ⟶ X)) (ε : K → ℤ) (j₀ : K → L.ι)
    (h₀ : ∀ y, y ∈ LB.wchart L ψ j₀) (u : Γ(Y, ⊤)ˣ) :
    ∃ t : LB.Gen (LB.LinComb L ψ ε), t.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : K → L.ι),
      r z ∈ LB.wchart L ψ j → gm r z (LB.wchart L ψ j) (t.s j) = trF ψ ε r z j j₀ * gm r z ⊤ u := by
  let t : LB.Gen (LB.LinComb L ψ ε) := ⟨fun j =>
    res (le_inf le_rfl (fun y _ => h₀ y) : LB.wchart L ψ j ≤ LB.wchart L ψ j ⊓ LB.wchart L ψ j₀)
      ((LB.LinComb L ψ ε).g j j₀) * res (le_top : LB.wchart L ψ j ≤ ⊤) u⟩
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : K → L.ι),
      r z ∈ LB.wchart L ψ j → gm r z (LB.wchart L ψ j) (t.s j) = trF ψ ε r z j j₀ * gm r z ⊤ u :=
    fun Z r z j hj => (map_mul _ _ _).trans (congrArg₂ (· * ·)
      ((gm_res r z _ hj _).trans (gm_linComb L ψ ε r z j j₀ hj (h₀ _))) (gm_res r z _ hj _))
  refine ⟨t, fun j j' => unit_ext fun y hy => ?_, key⟩
  refine ((gm_res _ y _ hy _).trans (key _ (𝟙 Y) y j hy.1)).trans (Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    (gm_linComb L ψ ε (𝟙 Y) y j j' hy.1 hy.2) ((gm_res _ y _ hy _).trans (key _ (𝟙 Y) y j' hy.2)))).symm)
  rw [← trF_trans hL ψ ε (𝟙 Y) y hy.1 hy.2 (h₀ _), _root_.mul_assoc]
  rfl
end GlobalTheory.TorsionIntegral
