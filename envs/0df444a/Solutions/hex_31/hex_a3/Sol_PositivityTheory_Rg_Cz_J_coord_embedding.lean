-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.coord_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:57:48.501109+00:00
-- url     : https://prove2.me/submissions/f6f78cb0-aaad-4e35-894c-c9325a858722

import Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Theorems.hex_df.hex_3b.Thm_PositivityTheory_Rg_Cz_J_coord_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution {E : Type} [Field E] (w : InfinitePlace E) (c : Cinf E) :
    coord w.embedding c = c w := by
  rw [coord_eq, InfinitePlace.mk_embedding, if_pos rfl]
end PositivityTheory.Rg.Cz.J
