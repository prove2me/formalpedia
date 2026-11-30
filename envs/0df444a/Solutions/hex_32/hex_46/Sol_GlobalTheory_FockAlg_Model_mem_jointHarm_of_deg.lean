-- Prove2me | solution 1 for GlobalTheory.FockAlg.Model.mem_jointHarm_of_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:08:40.966162+00:00
-- url     : https://prove2.me/submissions/64790777-76e0-49d5-bab7-23fd224a72e6

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
import Theorems.hex_38.hex_ff.Thm_GlobalTheory_FockAlg_Model_minusPart_of_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial
namespace GlobalTheory.FockAlg.Model
theorem _root_.solution {p q r s : ℕ} (P : Pol p q r s) (h : P.totalDegree ≤ 1) :
    P ∈ jointHarm p q r s :=
  ⟨fun _ _ => minusPart_of_deg _ _ h, fun _ _ => minusPart_of_deg _ _ h⟩
end GlobalTheory.FockAlg.Model
