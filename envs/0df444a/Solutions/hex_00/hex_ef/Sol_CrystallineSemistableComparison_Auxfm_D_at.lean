-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.D_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:10.639521+00:00
-- url     : https://prove2.me/submissions/107b58c3-bcb2-470d-8c01-c41fb44224ce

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
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution {k : ℕ} {x : ∀ p q, K.X p q} (hx : Sup K k x) (q : ℕ) :
    K.D x k (q + 1) = (-1 : ℤ) ^ k • K.dv k q (x k q) := by
  rw [K.D_apply]
  have h1 : K.Dh x k (q + 1) = 0 := by
    rcases k with _ | k
    · rfl
    · show K.dh k (q + 1) (x k (q + 1)) = 0; rw [hx k (q + 1) (by omega), map_zero]
  rw [h1, zero_add]; rfl
end CrystallineSemistableComparison.Auxfm
