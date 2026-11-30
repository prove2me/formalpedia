-- Prove2me | solution 1 for GlobalTheory.AbDual.triv_pull_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:25:41.737341+00:00
-- url     : https://prove2.me/submissions/f54a88e7-bf94-4e32-9d0e-81a3c7adc75c

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
variable [GrpObj A] [GrpObj B]
namespace GlobalTheory.AbDual
theorem _root_.solution {X X' : Scheme.{0}} {L : LB X} (hL : L.IsLB) (f : X' ⟶ X) {i : L.ι}
    (hi : ∀ y, f y ∈ L.U i) : Triv (L.pull f) := by
  have le : ∀ j, (L.pull f).U j ≤ f ⁻¹ᵁ (L.U (j PUnit.unit) ⊓ L.U i) := fun j y hy ↦ ⟨mem_pull.1 hy, hi y⟩
  refine ⟨⟨fun j ↦ res (le j) (pullU f _ (L.g (j PUnit.unit) i))⟩, (isGen_iff_germ _).2 fun y j j' hj hj' ↦ ?_⟩
  have k : ∀ j, y ∈ (L.pull f).U j → gm (𝟙 X') y _ (res (le j) (pullU f _ (L.g (j PUnit.unit) i))) =
      gm (𝟙 X' ≫ f) y _ (L.g (j PUnit.unit) i) := fun j hj ↦
    (gm_res (𝟙 X') y (le j) hj _).trans (gm_pull (𝟙 X') f y _ (le j hj) _)
  refine (k j hj).trans (Eq.trans ?_ (congrArg₂ (· * ·) (gm_pull_g L f (𝟙 X') y j j' hj hj') (k j' hj')).symm)
  exact (gm_cocycle hL (𝟙 X' ≫ f) y (mem_pull.1 hj) (mem_pull.1 hj') (hi y)).symm
end GlobalTheory.AbDual
