-- Prove2me | Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:06:59.093966+00:00
-- url     : https://prove2.me/theorems/92ae3528-28ad-5013-a632-ea2da786dd67
-- title:
--   Pi HBijective
-- statement:
--   Definitions and structural lemmas for Pi HBijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiHBijective.lean

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace GlobalTheory.CompanionTheory.CatCohProd
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type w}
def tup (F : ι → (C ⥤ ModuleCat.{w} R)) (n : ℕ) (g : ∀ i, Cn (F i) n) : Cn (piF F) n :=
  fun s i => g i s
end GlobalTheory.CompanionTheory.CatCohProd


