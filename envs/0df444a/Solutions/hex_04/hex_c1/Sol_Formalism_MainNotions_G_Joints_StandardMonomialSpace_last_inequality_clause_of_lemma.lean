-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.last_inequality_clause_of_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:04.53382+00:00
-- url     : https://prove2.me/submissions/2d43e45a-4028-4bdb-89da-01f17fafb82a

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : ConclusionB3 D) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (S : UniformizedDVR p O) : LastInequalityClause O := by
  intro N r K _ _ LL B hK L
  have hanti : StrictAnti (fun i : Fin N => N - i.val) := by
    intro a b hab
    have h1 := a.2
    have h2 := b.2
    have h3 : a.val < b.val := hab
    show N - b.val < N - a.val
    omega
  exact (h p O S N r K LL B (fun i => N - i.val) hK hanti (fun i => Nat.sub_pos_of_lt i.2) _
    (fun q hq => hq.1)).2.2 L rfl
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
