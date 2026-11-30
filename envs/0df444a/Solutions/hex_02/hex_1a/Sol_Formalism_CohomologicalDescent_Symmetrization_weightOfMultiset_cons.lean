-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.weightOfMultiset_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:38:45.425119+00:00
-- url     : https://prove2.me/submissions/83717aeb-b680-44a2-82ab-e2c41d47f7ec

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (v : R × P) (s : Multiset (R × P)) :
    weightOfMultiset (v ::ₘ s) = letterRoot v + weightOfMultiset s := by
  funext a
  rcases a with α | b
  · by_cases h : v.2 = α
    · subst h
      simp [weightOfMultiset, letterRoot, Multiset.countP_cons, add_comm]
    · have h' : ¬ α = v.2 := fun e => h e.symm
      simp [weightOfMultiset, letterRoot, Multiset.countP_cons, h, h']
  · by_cases h : v.1 = b
    · subst h
      simp [weightOfMultiset, letterRoot, Multiset.countP_cons, add_comm]
    · have h' : ¬ b = v.1 := fun e => h e.symm
      simp [weightOfMultiset, letterRoot, Multiset.countP_cons, h, h']
end Formalism.CohomologicalDescent.Symmetrization
