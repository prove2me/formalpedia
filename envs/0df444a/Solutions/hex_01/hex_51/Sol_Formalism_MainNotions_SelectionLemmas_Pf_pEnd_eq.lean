-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.pEnd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:30.281055+00:00
-- url     : https://prove2.me/submissions/a7a149a9-4cbe-4add-a728-4ef35495a529

import Definitions.hex_e6.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillKcolTau
import Definitions.hex_b7.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_MemColRangeOfLeEntry
import Theorems.hex_2e.hex_67.Thm_Formalism_MainNotions_SelectionLemmas_Pf_stg_eq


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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {N r : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (ν : Fin (N + 1) → Fin r → ℤ) : pEnd ν = stg ν N := by
  unfold pEnd
  rw [← stg_eq ν N (by omega)]
  rfl
end Formalism.MainNotions.SelectionLemmas.Pf
