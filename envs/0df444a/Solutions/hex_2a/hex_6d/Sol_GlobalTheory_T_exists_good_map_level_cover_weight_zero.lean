-- Prove2me | solution 1 for GlobalTheory.T.exists_good_map_level_cover_weight_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:55:46.578519+00:00
-- url     : https://prove2.me/submissions/9bdc422f-c26a-414e-9801-7e33761164c5

import Mathlib
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelCoverWeightZero
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_75.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelCoverWeightZeroStatement
import Theorems.hex_a8.hex_66.Thm_GlobalTheory_LvCover_exists_goodMap_rankZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), D.p + D.q = 0 →
    ∀ (l l' : Level H) (Xo : Moduli D l) (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (h : c'.F ≤ c.F)
      (Y : GlobalTheory.TorRef.GMod Xo c) (Y' : GlobalTheory.TorRef.GMod Xo' c'), ∃ r, GlobalTheory.LvCover.GoodMap h Y Y' r := by
  first | exact @GlobalTheory.LvCover.exists_goodMap_rankZero | exact GlobalTheory.LvCover.exists_goodMap_rankZero | (intros; apply GlobalTheory.LvCover.exists_goodMap_rankZero <;> assumption)
end _root_.GlobalTheory.T
