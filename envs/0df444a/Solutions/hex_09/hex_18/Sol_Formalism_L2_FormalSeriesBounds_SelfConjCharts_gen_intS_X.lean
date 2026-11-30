-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_intS_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:43:29.086236+00:00
-- url     : https://prove2.me/submissions/9953872e-530c-42bf-b9d4-63cb067e53b3

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_2b.hex_82.Thm_Formalism_BaseCaseIdentities_HasWtG_one
import Theorems.hex_9a.hex_46.Thm_Formalism_BaseCaseIdentities_HasWt_one
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {τ : Type} (x : τ) : IntS V (MvPowerSeries.X x : MvPowerSeries τ C) := by
  intro μ
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact VF.Ge.one
  · exact VF.Ge.zero 0
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
