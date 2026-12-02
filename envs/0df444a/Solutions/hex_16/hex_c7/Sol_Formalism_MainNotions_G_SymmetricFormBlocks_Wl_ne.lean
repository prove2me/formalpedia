-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.Wl_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:20:10.207174+00:00
-- url     : https://prove2.me/submissions/38a10665-77eb-4473-989a-04f495bb66ca

import Definitions.hex_9f.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
import Definitions.hex_84.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMSizeOf
import Theorems.hex_62.hex_fd.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cbox_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {dl : DCl X} {a : Fin X.s → ℕ} (ha : a ∈ cbox C0 CE1 CE2 X dl) (l : Fin X.s) :
    (Wl C0 CE1 CE2 X dl l).Nonempty := by
  have hbox := cbox_eq C0 CE1 CE2 X dl a ha
  have hW : a ∈ Fintype.piFinset (Wl C0 CE1 CE2 X dl) := hbox ▸ ha
  exact ⟨a l, Fintype.mem_piFinset.1 hW l⟩
end Formalism.MainNotions.G.SymmetricFormBlocks
