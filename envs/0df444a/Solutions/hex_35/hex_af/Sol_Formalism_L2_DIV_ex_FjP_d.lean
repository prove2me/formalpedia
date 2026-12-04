-- Prove2me | solution 1 for Formalism.L2.DIV.ex_FjP_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:23:38.854961+00:00
-- url     : https://prove2.me/submissions/ccd986cf-08a5-4d53-b7fe-62a9c5032671

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_9d.hex_c5.Thm_Formalism_L2_DIV_NumDatum_FjP_d
import Theorems.hex_41.hex_1e.Thm_Formalism_L2_DIV_ex_FRamD
import Theorems.hex_7e.hex_7f.Thm_Formalism_BasicNotions_primeClass_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
namespace Formalism.L2.DIV
theorem _root_.solution : numEx.FjP 1 7 = -1400 := by
  rw [numEx.FjP_d 1 (p := 7) (by show ¬ (7 = 3697 ∨ 7 = 7393); norm_num) (primeClass_d hostEx.toHostRaw), ex_FRamD]
end Formalism.L2.DIV
