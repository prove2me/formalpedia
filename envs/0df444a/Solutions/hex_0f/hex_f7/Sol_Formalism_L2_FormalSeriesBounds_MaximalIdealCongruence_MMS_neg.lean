-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.MMS.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:19.103486+00:00
-- url     : https://prove2.me/submissions/26ba71c1-0b83-4ae4-ab3b-15c4d5a28a4b

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_a6.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_neg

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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
namespace MMS
theorem _root_.solution {f : MvPowerSeries σ C} (hf : MMS V f) : MMS V (-f) := by
  intro μ
  rw [map_neg]
  exact mm_neg (hf μ)
end MMS
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
