-- Prove2me | solution 1 for Formalism.L2.DIV.ex_aPlus_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:03.100712+00:00
-- url     : https://prove2.me/submissions/6c76b31c-5a7d-4433-88b7-aaa95fb2edb6

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_e3.hex_79.Thm_Formalism_L2_DIV_ex_k
import Theorems.hex_2b.hex_d5.Thm_Formalism_L2_DIV_ex_m
import Theorems.hex_d3.hex_d7.Thm_Formalism_L2_DIV_ex_nV
import Theorems.hex_c4.hex_09.Thm_Formalism_L2_DIV_example_exponent_first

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
theorem _root_.solution (z : RPl numEx.R) : numEx.aPlus 1 z 0 = 109 := by
  have hs : numEx.sigPar z 0 = 24 := rfl
  unfold NumDatum.aPlus
  rw [hs, example_exponent_first, ex_nV, ex_k, ex_m]
  norm_num
end Formalism.L2.DIV
