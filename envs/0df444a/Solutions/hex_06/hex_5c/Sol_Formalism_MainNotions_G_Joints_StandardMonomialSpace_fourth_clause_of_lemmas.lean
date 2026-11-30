-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.fourth_clause_of_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:07:16.369519+00:00
-- url     : https://prove2.me/submissions/4d6c6173-a223-4091-bb9c-5de50fe71921

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_standard_polynomial_mem_bounds
import Theorems.hex_c7.hex_31.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_first_clause_segment_rename
import Theorems.hex_4d.hex_80.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segPairs_iff
import Theorems.hex_0e.hex_55.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segPPB_paths
import Theorems.hex_a4.hex_96.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jointType_le_biPol
import Theorems.hex_82.hex_29.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_fourth_clause

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB1 : RotatedSumBound D) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h3 : StandardBasisAllData O) (hB3 : LastInequalityClause O) : FourthClauseAtRing O := by
  intro n' r K _ _ _ F L₁ N₁ j m th o hV hK hm hchar
  have : CharZero O := hchar
  exact space_statement_fourth_clause F j O m th o (first_clause_segment_rename (K := K) F j O h3 m th o)
    (fun n _ b P I hI => (standard_polynomial_mem_bounds (segLL F j) b (h3 _ n _ b) P I hI).1)
    (fun b' b'' P1 P2 => jointType_le_biPol (KK O) (segLL F j) b' b'' P1 P2)
    (fun b' b'' P1 P2 => segPairs_iff F j D hB1 L₁ N₁ hV hK m hm th o b' b'' P1 P2)
    (fun B q hq => segPPB_paths F j D hB1 hK m th B q hq)
    (fun B => hB3 _ r K (segLL F j) B hK (segL F j m th))
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
