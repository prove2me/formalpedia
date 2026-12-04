-- Prove2me | solution 1 for Formalism.AtG.UnitPeriodBounds.perBd_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:01.884486+00:00
-- url     : https://prove2.me/submissions/8f0cb702-e13c-4fa7-872b-b1db95198e03

import Mathlib
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_af.hex_25.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_d7.hex_40.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_PairBoundsBalanceCondition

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
open Formalism.AtG.UnitPeriodBounds
open PlacesLyingOver Formalism.DivisionValues.PlaceSumConjugation
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.AtG.UnitPeriodBounds
theorem _root_.solution [StarRing K] {Bs : DefBase K} {Df : DefSide Bs} {Dc : DefCols Df} {u : Dc.Mem}
    {Nu : Submodule (𝓞 K) (Fin (Dc.a u) → K)} {t : Bs.Tup} {w : HeightOneSpectrum (𝓞 K)} {s s' : ℝ}
    (h : s' ≤ s) (H : PerBd Dc u Nu t w s) : PerBd Dc u Nu t w s' := by
  intro φ hφ F hF
  rcases H φ hφ F hF with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (le_trans h h1)
end Formalism.AtG.UnitPeriodBounds
