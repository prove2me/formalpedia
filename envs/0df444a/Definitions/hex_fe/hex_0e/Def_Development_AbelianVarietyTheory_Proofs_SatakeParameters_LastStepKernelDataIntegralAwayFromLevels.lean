-- Prove2me | Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T11:04:31.631787+00:00
-- url     : https://prove2.me/theorems/fe0ed2fe-c07a-5f57-a909-10aa7e02ef43
-- title:
--   Last Step Kernel Data Integral Away From Levels
-- statement:
--   Definitions and structural lemmas for Last Step Kernel Data Integral Away From Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepKernelDataIntegralAwayFromLevels.lean

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_b5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDataIntegralAwayFromLevels
import Theorems.hex_c5.hex_a4.Thm_GlobalTheory_CplTwoInt_ftY_intOff
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CplTwoInt_intOff_prod
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_CplTwoInt_repY_mem
import Theorems.hex_f5.hex_10.Thm_GlobalTheory_CplTwoInt_smul_symm_mem
import Theorems.hex_27.hex_74.Thm_GlobalTheory_PhiRootVal_phiGS_root
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_PhiRootVal_phiG_root
import Theorems.hex_3a.hex_e3.Thm_GlobalTheory_PhiRootVal_phiQ_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
namespace GlobalTheory.TopInt
open GlobalTheory.PhiRootVal (RootOrZero phiGS_root phiG_root phiQ_root)
open GlobalTheory.CplTwoInt (intOff_prod ftY_intOff smul_symm_mem repY_mem)
end GlobalTheory.TopInt


