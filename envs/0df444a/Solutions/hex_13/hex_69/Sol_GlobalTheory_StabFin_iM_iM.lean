-- Prove2me | solution 1 for GlobalTheory.StabFin.iM_iM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:54:56.450377+00:00
-- url     : https://prove2.me/submissions/db57caf8-2355-4791-be48-bf81ce060b92

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Theorems.hex_64.hex_62.Thm_GlobalTheory_StabFin_iC_iC
import Theorems.hex_2c.hex_8c.Thm_GlobalTheory_StabFin_jM_iM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.StabFin
theorem _root_.solution (P : Pair G) (a : FM P) : iM P (iM P a) = a :=
  jM_injective P (by rw [jM_iM, jM_iM, iC_iC])
end GlobalTheory.StabFin
