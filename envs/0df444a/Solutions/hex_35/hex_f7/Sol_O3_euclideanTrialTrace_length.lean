-- Prove2me | solution 1 for O3.euclideanTrialTrace_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:48.297524+00:00
-- url     : https://prove2.me/submissions/0782832e-ee9f-4f7d-8125-e70b4c2a1a21

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d m n : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin m → Vec d) (newIterates : Fin n → Vec d)
    (terminalDescent : Vec d) :
    (euclideanTrialTrace oracle y accelerated newIterates terminalDescent).length =
      euclideanTrialCallBudget m n := by
  simp [euclideanTrialTrace, euclideanTrialCallBudget]
  omega
end O3
