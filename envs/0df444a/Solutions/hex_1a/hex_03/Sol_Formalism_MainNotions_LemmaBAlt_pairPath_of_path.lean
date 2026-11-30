-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.pairPath_of_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:45.77913+00:00
-- url     : https://prove2.me/submissions/e8127713-3e3c-4d37-a003-8271f0ecafc0

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Theorems.hex_38.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_prvB1_of_D7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) {N r K : ℕ} [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (hK : N + r ≤ K) (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ)
    (h : ∃ P : PPath (r + K) N LL B, P.mu = joinPT nu ka) : PairPath LL B nu ka := by
  obtain ⟨b', b'', h1, h2, h3, _⟩ := (prvB1_of_D7 D N r K LL B hK nu ka).1 h
  exact ⟨b', b'', h1, h2, h3⟩
end Formalism.MainNotions.LemmaBAlt
