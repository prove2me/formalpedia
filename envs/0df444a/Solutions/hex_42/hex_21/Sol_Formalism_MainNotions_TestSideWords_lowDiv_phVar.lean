-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.lowDiv_phVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:11.216808+00:00
-- url     : https://prove2.me/submissions/b29b6bb5-863d-46b6-9cf4-d0a70c705de8

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
import Theorems.hex_7d.hex_2c.Thm_Formalism_MainNotions_TestSideWords_lowDiv_single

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.PlaneGramData Formalism.MainNotions.Pf14
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (hG : GeoOK Fr p nL) (j : ℕ) (hj : j < Fr.J) (y : ℤ) (hy : y ∈ Fr.letters (j : ℤ))
    (c : Fin (m + 1)) (e : ℕ) :
    LowDiv Fr p hk nL (Finsupp.single (posOf n' y, c) (p ^ Fr.dist (j : ℤ) y * e)) := by
  apply lowDiv_single
  intro x' hx'
  have hpos : posOf n' (posTL Fr x') = posOf n' y := by
    rcases hx' with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.fst hb
  exact Dvd.dvd.mul_right (hG j hj y hy x' hpos) e
end Formalism.MainNotions.TestSideWords
