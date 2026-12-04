-- Prove2me | solution 1 for PositivityTheory.ThK.SplitAsm.valuation_integers_eq_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:29.038259+00:00
-- url     : https://prove2.me/submissions/68eba2b1-b0c4-4068-ad2b-4e46db8284f7

import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Definitions.hex_2d.hex_80.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ValuationIntegersEqCompletion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.ThK.SplitAsm
theorem _root_.solution : IntEq := by
  intro F _ _ v x
  haveI : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  have h := (ValuativeRel.isEquiv (valuation (v.adicCompletion F))
    (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))).le_one_iff_le_one (x := x)
  exact h
end PositivityTheory.ThK.SplitAsm
