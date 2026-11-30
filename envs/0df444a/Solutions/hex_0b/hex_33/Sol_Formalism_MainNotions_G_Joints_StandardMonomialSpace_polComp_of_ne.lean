-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:11:44.861891+00:00
-- url     : https://prove2.me/submissions/b1a96b55-0f9f-4fb1-8961-9ba4b89a0c6f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_81.hex_43.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_of_disjoint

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
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d d' : ι → ℕ) (A : MvPolynomial (ι × Fin n) R)
    (hA : A ∈ Pol R n d') (hd : d ≠ d') : polComp R n d A = 0 := by
  refine suppProj_of_disjoint R _ {m | ∀ i, multideg m i = d' i} A hA ?_
  rw [Set.disjoint_left]
  intro m h1 h2
  have h1' : ∀ i, multideg m i = d i := h1
  have h2' : ∀ i, multideg m i = d' i := h2
  exact hd (funext fun i => (h1' i).symm.trans (h2' i))
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
