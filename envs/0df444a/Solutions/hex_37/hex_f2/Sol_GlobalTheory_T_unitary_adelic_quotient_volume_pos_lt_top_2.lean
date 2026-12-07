-- Prove2me | solution 2 for GlobalTheory.T.unitary_adelic_quotient_volume_pos_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:44.992821+00:00
-- url     : https://prove2.me/submissions/e6f559d9-5c9e-46c0-8267-d470682401c1

import Mathlib
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAdelicQuotientVolumePosLtTop
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_d4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAdelicQuotientVolumePosLtTopStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_3f.hex_77.Thm_GlobalTheory_FlagMeas_fundDom_volume_pos_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : VolumeStep → ∀ (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA), I.IsFundDom (I.muA μf) fund → ∀ p q : ℕ, HasSig I p q → 2 ≤ p → 0 < I.muA μf fund ∧ I.muA μf fund < ⊤ := by
  first | exact @GlobalTheory.FlagMeas.fundDom_volume_pos_lt_top | exact GlobalTheory.FlagMeas.fundDom_volume_pos_lt_top | (intros; apply GlobalTheory.FlagMeas.fundDom_volume_pos_lt_top <;> assumption)
end _root_.GlobalTheory.T
