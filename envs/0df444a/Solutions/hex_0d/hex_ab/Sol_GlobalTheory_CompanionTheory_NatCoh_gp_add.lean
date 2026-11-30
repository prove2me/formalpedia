-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.gp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:46.48264+00:00
-- url     : https://prove2.me/submissions/6fdb85e9-2174-4aa0-8e58-ed6b21ed0a6f

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_NatCoh_map_eq_gp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution (a b : ℕ) (v : Vv N) : gp N (a + b) v = gp N b (gp N a v) := by
  have : (N.map (X := SingleObj.star _) (Y := SingleObj.star _)
      ((show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star _ from Multiplicative.ofAdd a) ≫
        (show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star _ from Multiplicative.ofAdd b))).hom v =
      gp N b (gp N a v) := by
    rw [N.map_comp]; rfl
  rw [← this, map_eq_gp, val_comp]
  rfl
end GlobalTheory.CompanionTheory.NatCoh
