-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.D_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:13.145331+00:00
-- url     : https://prove2.me/submissions/b82e3028-0b11-4281-b9da-25e45ff48841

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_a9.hex_a5.Thm_CrystallineSemistableComparison_Auxfm_D_Bf
import Theorems.hex_47.hex_7d.Thm_P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f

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
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) {n : ℕ} (y : ∀ p q, L.X p q) (hDy : L.D y = 0) (m : R)
    (a : ∀ p q, K.X p q) {w : ∀ p q, L.X p q} (hw : w ∈ Bf L n) :
    L.D (m • y - Φ φ a - w) = - Φ φ (K.D a) := by
  rw [map_sub, map_sub, map_smul, hDy, D_Bf L hw, Φ_D]; simp
end CrystallineSemistableComparison.Auxfm
