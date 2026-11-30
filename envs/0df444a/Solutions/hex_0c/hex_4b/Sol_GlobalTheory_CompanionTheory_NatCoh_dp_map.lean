-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.dp_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:09:39.182182+00:00
-- url     : https://prove2.me/submissions/d7dc9214-a7e8-43d6-8eab-1c822a623fb9

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton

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
theorem _root_.solution {n : ℕ} (g : Vv N →ₗ[R] Vv N) (φ : Ch n → Vv N) (s : Ch (n + 1)) :
    dp N (fun x => g (φ x)) s = g (dp N φ s) := by
  simp [dp, map_sum, map_zsmul]
end GlobalTheory.CompanionTheory.NatCoh
