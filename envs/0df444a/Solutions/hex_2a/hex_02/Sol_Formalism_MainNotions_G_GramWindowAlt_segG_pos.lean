-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.segG_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:09:45.253308+00:00
-- url     : https://prove2.me/submissions/261fb4d4-408b-42f8-9446-1f6a8af4815c

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : 1 ≤ segG TT j := by
  unfold segG
  split_ifs with h
  · exact (segStart TT j).pos
  · exact Nat.one_le_iff_ne_zero.mpr h
end Formalism.MainNotions.G.GramWindowAlt
