-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.mass_volume_of_all_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:54.281122+00:00
-- url     : https://prove2.me/submissions/c2773a9f-d52e-4462-985c-09838d575f9f

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (ha : projection_sandwich_lattice D) (hE : projection_lemma_base_level D) : Conclusion2 D := by
  intro W P Q h1 h2 h3 s hs
  obtain ⟨x, hx⟩ := ha W P Q h1 h2 h3 s hs
  exact ⟨x, hx, hE W P Q h1 h2 h3 s hs x hx⟩
end Formalism.MainNotions.StandardLattice
