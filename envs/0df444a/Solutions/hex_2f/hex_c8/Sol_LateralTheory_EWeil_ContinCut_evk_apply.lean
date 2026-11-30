-- Prove2me | solution 1 for LateralTheory.EWeil.ContinCut.evk_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:30:58.736562+00:00
-- url     : https://prove2.me/submissions/ccb20e9d-d778-40eb-a479-05161e3e9b7e

import Definitions.hex_5a.hex_0a.Def_Development_EtaleCohomology_WeilConjectures_CurveCut
import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.ContinCut
universe u v
namespace LateralTheory.EWeil.ContinCut
theorem _root_.solution (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) (k : ℕ) (x : Hl l E n i) : evk l E n i k x = x.1 k := rfl
end LateralTheory.EWeil.ContinCut
