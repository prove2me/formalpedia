-- Prove2me | solution 1 for Formalism.AtG.root_of_unity_valuation_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:54.362008+00:00
-- url     : https://prove2.me/submissions/9d0291ad-9692-4377-b4dd-7e7eec968586

import Mathlib
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_af.hex_25.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_d7.hex_40.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_PairBoundsBalanceCondition
import Theorems.hex_98.hex_f4.Thm_P2M_Formalism_AtG_PlacesLyingOver_vw_one__28bf26232646
import Theorems.hex_d4.hex_cf.Thm_P2M_Formalism_AtG_PlacesLyingOver_vw_pow__9924e0b1be45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw conjPl PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols SPer IndefNum IndefCore)
open Formalism.L2.GlobalTheoryTheory (Arith.Cst Arith.Lev Arith.Lev.admitted Arith.sg Arith.elt Arith.eltBar Arith.pOf Arith.EatT)
noncomputable section
open Formalism Formalism.AtG
open PlacesLyingOver UnitPeriodBounds Formalism.DivisionValues.PlaceSumConjugation Formalism.DivisionValues.ValuationRepresentative
namespace Formalism.AtG
theorem _root_.solution : RootOfUnityIsUnit := by
  intro K _ _ c n hn hc w
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hc
    exact zero_ne_one hc
  have h := vw_pow' w c hc0 n
  rw [hc, vw_one'] at h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · exact absurd h1 hn'
  · exact h1
end Formalism.AtG
