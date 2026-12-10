-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.rest5aMono_of_B
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:50:04.613986+00:00
-- url     : https://prove2.me/submissions/1b22bbd8-441b-4122-91ae-3e3dcc558d27

import Theorems.hex_a7.hex_e3.Thm_Formalism_MainNotions_PairMembershipBlocks_rest5aMonoStep_of_B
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : PlanePairsOnBlocks D CLa Ck Crk Cdeg) :
    Lemma5aMonomial D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨C₁, hC₁, hC⟩ := h hA
  exact ⟨C₁, hC₁, fun C hCC => Formalism.MainNotions.PairMembershipBlocks.rest5aMonoStep_of_B C CLa (hC C hCC)⟩
