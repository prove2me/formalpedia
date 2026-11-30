-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:51.906633+00:00
-- url     : https://prove2.me/submissions/58e70cd4-5398-48d5-96d4-93ba94ce285f

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_a5.hex_10.Thm_GlobalTheory_CompanionTheory_NatCoh_d_EE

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
theorem _root_.solution {p : ℕ} (f : Ch (p + 1) → Vv N) (hf : d N (p + 1) (f : Cn N (p + 1)) = 0) (a b : ℕ) (m : Ch p) :
    dp N (fun x => f (E b x)) (E a m) + (-1 : ℤ) ^ (p + 1) • f (E (a + b) m) +
      (-1 : ℤ) ^ (p + 2) • gp N b (f (E a m)) = 0 :=
  (d_EE N f a b m).symm.trans (congrFun hf (E b (E a m)))
end GlobalTheory.CompanionTheory.NatCoh
