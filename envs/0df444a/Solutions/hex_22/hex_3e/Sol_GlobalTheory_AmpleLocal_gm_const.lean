-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.gm_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:35:04.609704+00:00
-- url     : https://prove2.me/submissions/6efd412f-e360-444f-9d81-ef756e55556b

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (L : LB X) (j : Y ⟶ X) (N : ℕ) (y : Y) (i i' : L.ι) (hi : j y ∈ L.U i) (hi' : j y ∈ L.U i') :
    (gm (𝟙 Y) y _ ((LB.LinComb L (K := Fin N) (fun _ => j) (fun _ => 1)).g (fun _ => i) (fun _ => i'))).val =
      (gm j y _ (L.g i i')).val ^ N := by
  refine (congrArg Units.val (gm_linComb L _ _ (𝟙 _) y _ _ (Set.mem_iInter.2 fun _ => hi)
    (Set.mem_iInter.2 fun _ => hi'))).trans ?_
  simp only [zpow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val,
    Category.id_comp]
end GlobalTheory.AmpleLocal
