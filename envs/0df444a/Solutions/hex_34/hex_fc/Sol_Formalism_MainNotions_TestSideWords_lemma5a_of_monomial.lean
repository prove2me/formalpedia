-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.lemma5a_of_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:41.921216+00:00
-- url     : https://prove2.me/submissions/72be656e-07b2-49b8-b82c-75d10ccc6c7e

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Theorems.hex_50.hex_f7.Thm_Formalism_MainNotions_TestSideWords_conclusionAt_of_monomialAt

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : Lemma5aMonomial D CLa Ck Crk Cdeg) :
    Lemma5aTheoremII D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨C₁, h1, h2⟩ := h hA
  exact ⟨C₁, h1, fun C hC => conclusionAt_of_monomialAt C CLa (h2 C hC)⟩
end Formalism.MainNotions.TestSideWords
