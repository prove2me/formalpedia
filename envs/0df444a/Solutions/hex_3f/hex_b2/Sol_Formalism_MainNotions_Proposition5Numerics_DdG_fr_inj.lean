-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.fr_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:09:59.357488+00:00
-- url     : https://prove2.me/submissions/92838e89-9afa-444f-bc9c-a8f8f2a7fea0

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Theorems.hex_40.hex_48.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_lt
import Theorems.hex_63.hex_41.Thm_Formalism_MainNotions_Pf14_fr_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution (hm : ∀ j : ℤ, ∀ i, i + 1 < r → Fr.fr j i < Fr.fr j (i + 1)) (j : ℤ) {i k : ℕ}
    (hi : i < r) (hk : k < r) (h : Fr.fr j i = Fr.fr j k) : i = k := by
  rcases lt_trichotomy i k with hlt | heq | hgt
  · exact absurd h (fr_lt Fr hm j hlt hk).ne
  · exact heq
  · exact absurd h (fr_lt Fr hm j hgt hi).ne'
end Formalism.MainNotions.Proposition5Numerics.DdG
