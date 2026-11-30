-- Prove2me | Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:01:05.739321+00:00
-- url     : https://prove2.me/theorems/bf550fbd-f02e-4ff6-b2a0-676bb5604e0d
-- title:
--   Very Ample By Of Rel Ample
-- statement:
--   Definitions and structural lemmas for Very Ample By Of Rel Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/VeryAmpleByOfRelAmple.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbLaw
def chartPullPw {X : Scheme.{0}} (H : LB X) (N : ℕ) :
    ChartPull (pw H N) (LB.LinComb H (K := Fin N) (fun _ => 𝟙 X) (fun _ => 1)) (𝟙 X) :=
  have le : ∀ i : H.ι, H.U i ≤ LB.wchart H (K := Fin N) (fun _ => 𝟙 X) (fun _ => i) :=
    fun _ _ hy => Set.mem_iInter.2 fun _ => hy
  { idx := fun i _ => i
    le := le
    g := fun y i j hi hj => by
      refine Eq.trans ?_ (gm_linComb H (K := Fin N) (fun _ => 𝟙 X) (fun _ => 1) (𝟙 X) y _ _
        (le i hi) (le j hj)).symm
      refine (map_zpow (gm (𝟙 X) y (H.U i ⊓ H.U j)) (H.g i j) (N : ℤ)).trans ?_
      simp only [zpow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_natCast,
        Category.id_comp] }
end GlobalTheory.AbLaw


