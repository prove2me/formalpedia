-- Prove2me | solution 1 for CrystallineSemistableComparison.B.cl_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:45:43.543977+00:00
-- url     : https://prove2.me/submissions/2175b3fa-cb9f-4fb1-874d-31e90e02d22c

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial
import Theorems.hex_41.hex_ee.Thm_CrystallineSemistableComparison_P_res_transfer
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.B
theorem _root_.solution (k : Fin m) :
    (cx (clL k ⋙ clU k ⋙ G)).ResUpTo 1 ((Mor.restrict (clU k ⋙ G) (clL k)).hom.f 0 ∘ₗ
      aug (clU k ⋙ G) fun T => ((clU k ⋙ G).map ((clInit k).to T)).hom) := by
  have hi := CrystallineSemistableComparison.P.initial (clU k ⋙ G) _ (clInit k)
  have hb : ∀ n, UpTo (1 : R) ((Mor.restrict (clU k ⋙ G) (clL k)).hom.mapH n) := fun n =>
    (CrystallineSemistableComparison.P.upTo_alg ((Mor.restrict (clU k ⋙ G) (clL k)).hom.mapH n) LinearMap.id 1 1).2.2.2.2.mpr
      (CrystallineSemistableComparison.P.adj (clU k ⋙ G) (clL k) (clU k) (cl_gc k).adjunction n)
  have := (CrystallineSemistableComparison.P.res_transfer (Mor.restrict (clU k ⋙ G) (clL k)).hom _ 1 1 hb).1 hi
  rwa [mul_one] at this
end CrystallineSemistableComparison.B
