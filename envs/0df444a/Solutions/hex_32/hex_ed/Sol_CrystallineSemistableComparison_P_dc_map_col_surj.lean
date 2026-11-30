-- Prove2me | solution 1 for CrystallineSemistableComparison.P.dc_map_col_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:12:04.635473+00:00
-- url     : https://prove2.me/submissions/9fa9cb43-e6fc-4d22-8f07-89fa0fb44f31

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_26.hex_4f.Thm_CrystallineSemistableComparison_Auxfm_surj_mk
import Theorems.hex_b9.hex_2c.Thm_CrystallineSemistableComparison_Auxfm_tot_B
import Theorems.hex_8e.hex_01.Thm_CrystallineSemistableComparison_Auxfm_surj_main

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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R} (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ), (∀ p q, p + q = n → SurjUpTo s ((φ.col p).mapH q)) → (∀ p q, p + q = n + 1 → InjUpTo s ((φ.col p).mapH q)) → SurjUpTo (s ^ (2 * n + 3)) (φ.tot.mapH n) := by
  intro R _ K L φ s n hS hI
  apply CrystallineSemistableComparison.Auxfm.surj_mk
  intro y hy
  have hDy : L.D y.1 = 0 := congrArg Subtype.val hy
  obtain ⟨x, hx, hDx, hm⟩ := CrystallineSemistableComparison.Auxfm.surj_main φ s n hS hI y.1 y.2 hDy
  refine ⟨⟨x, hx⟩, Subtype.ext hDx, ?_⟩
  rw [CrystallineSemistableComparison.Auxfm.tot_B]
  exact hm
end CrystallineSemistableComparison.P
