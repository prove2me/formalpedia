-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.FjP_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:59:58.180245+00:00
-- url     : https://prove2.me/submissions/b02709d8-0712-453a-90ab-deb0ec39f3b4

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_15.hex_1d.Thm_Formalism_L2_DIV_NumDatum_eq_d_of_ramD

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
variable (j : ℕ) {p : ℕ}
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (hX : N.sc.X'' N.R.n < (p : ℝ)) (hg : ¬ (p = N.g 0 ∨ p = N.g 1)) (hd : p ≠ N.d) : N.FjP j p = 0 := by
  unfold NumDatum.FjP
  have hr : N.cls p ≠ PrimeClass.ramD := fun h => hd (eq_d_of_ramD h)
  rw [if_neg hg, if_neg hr, if_neg (fun h => absurd h.2 (not_le.mpr hX))]
end Formalism.L2.DIV.NumDatum
