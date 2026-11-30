-- Prove2me | solution 1 for GlobalTheory.TorsionFixedAut.twistGen_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:29:07.685338+00:00
-- url     : https://prove2.me/submissions/6331bdb3-585d-4686-ab87-e25305230daa

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_b6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqIdOfFixesTorsion
import Theorems.hex_71.hex_5e.Thm_GlobalTheory_TorsionFixedAut_isGen_of_germs
import Theorems.hex_e3.hex_04.Thm_GlobalTheory_TorsionFixedAut_gm_twistGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionFixedAut
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
variable {σ : X ⟶ X} (c : LB.Gen (LB.LinComb L (K := Fin 2) ![σ, 𝟙 X] ![1, -1]))
namespace GlobalTheory.TorsionFixedAut
theorem _root_.solution (hc : c.IsGen) (φ : K → (Y ⟶ X)) (ε : K → ℤ) : (twistGen c φ ε).IsGen := by
  refine isGen_of_germs _ fun y j j' hj hj' => ?_
  rw [gm_twistGen c φ ε (𝟙 Y) y j hj, gm_twistGen c φ ε (𝟙 Y) y j' hj', trF, Fintype.prod_prod_type,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gen_trans (DVR.pullGen_isGen _ _ _ _ hc (φ k)) (𝟙 Y) y (j := fun b => j (k, b)) (j' := fun b => j' (k, b))
    (Set.mem_iInter.2 fun b => Set.mem_iInter.1 hj (k, b)) (Set.mem_iInter.2 fun b => Set.mem_iInter.1 hj' (k, b)),
    mul_zpow, trF, ← Finset.prod_zpow]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← zpow_mul, mul_comm]
end GlobalTheory.TorsionFixedAut
