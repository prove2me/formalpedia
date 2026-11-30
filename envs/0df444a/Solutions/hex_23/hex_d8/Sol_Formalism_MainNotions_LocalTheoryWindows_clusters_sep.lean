-- Prove2me | solution 1 for Formalism.MainNotions.LocalTheoryWindows.clusters_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:43.973528+00:00
-- url     : https://prove2.me/submissions/e5c364c5-a337-46af-a311-c4edb03069fa

import Mathlib
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_98.hex_e7.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColTwoStep
import Definitions.hex_d2.hex_68.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ArcExp
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalTheoryWindows
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
namespace Formalism.MainNotions.LocalTheoryWindows
theorem _root_.solution {n : ℕ} {j : ℕ} {thick : ZMod n → Prop} (h : Formalism.MainNotions.TruncatedSeriesCountingBounds.Clusters j thick) :
    ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k') := by
  intro a ha k hk1 hkj hak k' hk'1 hk'j
  rcases h a ha with h1 | ⟨d, hd1, hdj, _, h2⟩
  · exact absurd hak (h1 k hk1 hkj)
  · have hkd : k = d := by
      by_contra hne
      exact h2 k hk1 (by omega) hne hak
    subst hkd
    have := h2 (k + k') (by omega) (by omega) (by omega)
    rwa [Nat.cast_add, ← sub_sub] at this
end Formalism.MainNotions.LocalTheoryWindows
