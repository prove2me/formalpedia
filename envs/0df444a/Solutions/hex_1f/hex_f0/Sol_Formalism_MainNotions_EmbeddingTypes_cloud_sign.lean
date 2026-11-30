-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.cloud_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:26:44.030044+00:00
-- url     : https://prove2.me/submissions/2a62c7c4-bcf7-4075-b551-9bd38bf8e09e

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (sgn : ℤ) (C : Finset ℤ) (s : ℚ) (hs : 0 < s)
    (h : ∀ a ∈ C, s ≤ ((sgn * a : ℤ) : ℚ)) : ∀ a ∈ C, 0 < sgn * a := by
  intro a ha
  have h2 : (0 : ℚ) < ((sgn * a : ℤ) : ℚ) := lt_of_lt_of_le hs (h a ha)
  exact_mod_cast h2
end Formalism.MainNotions.EmbeddingTypes
