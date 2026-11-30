-- Prove2me | solution 1 for CrystallineSemistableComparison.P.dc_map_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:14:25.019855+00:00
-- url     : https://prove2.me/submissions/8c5fcdb5-9e47-479d-8e18-24bbc6725b23

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_32.hex_ed.Thm_CrystallineSemistableComparison_P_dc_map_col_surj
import Theorems.hex_5c.hex_32.Thm_CrystallineSemistableComparison_P_dc_map_col_inj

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
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R} (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ), (∀ p q, p + q ≤ n + 1 → UpTo s ((φ.col p).mapH q)) → UpTo (s ^ (2 * n + 3)) (φ.tot.mapH n) := by
  intro R _ K L φ s n h
  exact ⟨CrystallineSemistableComparison.P.dc_map_col_inj φ s n (fun p q _ => (h p q (by omega)).2) (fun p q _ => (h p q (by omega)).1),
    CrystallineSemistableComparison.P.dc_map_col_surj φ s n (fun p q _ => (h p q (by omega)).2) (fun p q _ => (h p q (by omega)).1)⟩
end CrystallineSemistableComparison.P
