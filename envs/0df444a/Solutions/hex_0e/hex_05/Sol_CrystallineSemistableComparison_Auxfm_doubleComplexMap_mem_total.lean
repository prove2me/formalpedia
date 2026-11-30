-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.doubleComplexMap_mem_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:47:57.535447+00:00
-- url     : https://prove2.me/submissions/d0e34f1a-08cc-4753-aaeb-55e3c6b9f675

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R]
variable (K : DCx.{w} R)
variable {K} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) {n : ℕ} {x : ∀ p q, K.X p q} (hx : x ∈ K.T n) : Φ φ x ∈ L.T n := by
  intro p q h; change φ.f p q (x p q) = 0; rw [hx p q h, map_zero]
end CrystallineSemistableComparison.Auxfm
