-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_zero__57088affb967
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:55.404644+00:00
-- url     : https://prove2.me/submissions/a4da33ed-0a28-49c0-bc2b-fb576c947816

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable {σ τ K : Type} [Field K]
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
theorem _root_.solution {b : σ → MvPowerSeries τ K} (hb : MvPowerSeries.HasSubst b) :
    MvPowerSeries.subst b (0 : MvPowerSeries σ K) = 0 := by
  rw [← MvPowerSeries.coe_substAlgHom hb, map_zero]
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
