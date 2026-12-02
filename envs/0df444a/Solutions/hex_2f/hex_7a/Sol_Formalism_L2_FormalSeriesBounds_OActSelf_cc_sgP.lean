-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.cc_sgP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:20.381443+00:00
-- url     : https://prove2.me/submissions/107d6c87-3589-4521-a975-cb6206c06526

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Theorems.hex_74.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_cc_dh
import Theorems.hex_83.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_zero
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (Y : FBChart C V O dd) (w : Fin dd → C) : constantCoeff (Y.sgP w) = 0 := by
  unfold FBChart.sgP
  simp only [map_neg, map_sum, map_mul, constantCoeff_ev constant_zero_first_zero, cc_dh, mul_zero, Finset.sum_const_zero, neg_zero]
end Formalism.L2.FormalSeriesBounds.OActSelf
