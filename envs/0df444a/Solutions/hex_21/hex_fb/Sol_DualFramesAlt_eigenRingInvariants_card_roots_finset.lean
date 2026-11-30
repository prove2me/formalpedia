-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.card_roots_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:14.527933+00:00
-- url     : https://prove2.me/submissions/da489795-9b51-4ce4-9c6c-8ae1122a744f

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_9f.hex_4a.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_exists_prim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) :
    (Polynomial.nthRootsFinset s (1 : ℤ_[l])).card = s := by
  obtain ⟨ω₀, hω₀⟩ := ConcreteDictionaryLemmas.exists_prim (l := l) e s hes
  exact hω₀.card_nthRootsFinset
end DualFramesAlt.eigenRingInvariants
