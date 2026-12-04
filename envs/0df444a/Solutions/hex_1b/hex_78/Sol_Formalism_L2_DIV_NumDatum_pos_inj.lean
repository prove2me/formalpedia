-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.pos_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:54:35.128227+00:00
-- url     : https://prove2.me/submissions/a3a702db-c7bd-4b49-80dc-72565e78e2ce

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_22.hex_eb.Thm_Formalism_L2_DIV_NumDatum_pos_add
import Theorems.hex_8a.hex_1c.Thm_Formalism_L2_DIV_NumDatum_pos_fix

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
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (p : ℕ) (z : RPl N.R) (a b : ℕ) (ha : a < N.ordP p) (hb : b < N.ordP p)
    (h : N.pos p z a = N.pos p z b) : a = b := by
  rcases le_total a b with hab | hab
  · have h' : N.pos p (N.pos p z a) (b - a) = N.pos p z a := by
      rw [N.pos_add, show a + (b - a) = b by omega, h]
    have hd := Nat.eq_zero_of_dvd_of_lt (N.pos_fix p _ _ h') (by omega)
    omega
  · have h' : N.pos p (N.pos p z b) (a - b) = N.pos p z b := by
      rw [N.pos_add, show b + (a - b) = a by omega, h]
    have hd := Nat.eq_zero_of_dvd_of_lt (N.pos_fix p _ _ h') (by omega)
    omega
end Formalism.L2.DIV.NumDatum
