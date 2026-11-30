-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.nabMapSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:50.433064+00:00
-- url     : https://prove2.me/submissions/c363a527-e495-4567-89cb-6ec594bae297

import Definitions.hex_62.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieDesc
import Definitions.hex_c4.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGaugeMapSt
import Definitions.hex_69.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePNabMapSt
import Theorems.hex_e3.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_MapFB_map_nabValN
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_MapFB_constantCoeff_eval_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open MvPowerSeries MapFB Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : NabMapSt Xo c := by
  intro T io y C3 C _ _ V ι k Y hY a n f P
  have hga : (a3B C3).IsCanonGauge T.Fr (a3h C3) := by
    let := io.toAlgebra
    exact C3.ch.gauge
  have hcc : constantCoeff (a3h C3) = 0 := by
    have e := congrArg constantCoeff hga.ax0
    rwa [constantCoeff_eval_pair _ _ zc_zero (by simp), map_zero] at e
  unfold FBChart.nab chartDerivativeCoefficient
  rw [hY.h, hY.w0, hY.k]
  exact map_nabValN ι (a3B C3) Y.B hY.F hY.act (a3h C3) hcc H.w0 k f _ _ P
end Formalism.L2.FormalSeriesBounds
