-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_class_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:24:07.505653+00:00
-- url     : https://prove2.me/submissions/11428c1e-6d5e-42e1-973c-938b1561e1be

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions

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
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (p : ℕ) : (host2 B u0 ex).cls p = (host2 B u0' ex').cls p := rfl
end Formalism.MainNotions.Inhab
