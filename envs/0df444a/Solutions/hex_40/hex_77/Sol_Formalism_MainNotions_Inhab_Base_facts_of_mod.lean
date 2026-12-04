-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.Base.facts_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:20:10.307342+00:00
-- url     : https://prove2.me/submissions/47c6fd9d-7307-4782-bd88-ee717b5ae7a8

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_7b.hex_78.Thm_Formalism_MainNotions_Inhab_one_mod_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
open Formalism.MainNotions.Inhab.Base
namespace Formalism.MainNotions.Inhab.Base
theorem _root_.solution {g : ℕ} (hp : g.Prime) (hg : g ≡ 1 [MOD B.condN]) :
    ¬ g ∣ B.condN ∧ g ∉ B.small ∧ g ≠ 2 ∧ g ≠ B.q ∧ g ≠ B.d ∧ jacobiSym (-(B.q : ℤ)) g = 1 ∧
      jacobiSym (-(B.d : ℤ)) g = 1 :=
  one_mod_facts B.toHostRaw hp.one_lt hg
end Formalism.MainNotions.Inhab.Base
