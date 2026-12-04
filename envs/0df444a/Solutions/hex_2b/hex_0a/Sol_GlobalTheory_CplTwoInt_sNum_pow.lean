-- Prove2me | solution 1 for GlobalTheory.CplTwoInt.sNum_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:13.319035+00:00
-- url     : https://prove2.me/submissions/75c292fc-fe32-4094-8031-ed689e5410e8

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevelsStatement
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_b5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDataIntegralAwayFromLevels
import Theorems.hex_61.hex_51.Thm_GlobalTheory_GO_ChRoot_intAt_natCast
import Theorems.hex_13.hex_85.Thm_GlobalTheory_GO_ChRoot_psi_root
import Theorems.hex_01.hex_6b.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_one__45af6a46dbdd
import Theorems.hex_09.hex_db.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed
import Theorems.hex_bb.hex_c5.Thm_P2M_GlobalTheory_GO_ChRoot_mem_stdAt__6cb3064148a4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.CplTwoInt
open GlobalTheory.GO.ChRoot (mem_stdAt' intAt_natCast intAt_one' intAt_zero' psi_root)
namespace GlobalTheory.CplTwoInt
theorem _root_.solution {S : Finset ℕ} {a : ℕ} (h : SNum S a) (k : ℕ) : SNum S (a ^ k) :=
  ⟨pow_pos h.1 k, fun q hq hd => h.2 q hq (hq.dvd_of_dvd_pow hd)⟩
end GlobalTheory.CplTwoInt
