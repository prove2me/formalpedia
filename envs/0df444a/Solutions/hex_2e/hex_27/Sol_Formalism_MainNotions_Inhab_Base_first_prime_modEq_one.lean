-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.Base.first_prime_modEq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:20.718777+00:00
-- url     : https://prove2.me/submissions/bc2ea77d-9abb-4c25-86ce-f9c8728e43be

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
open Formalism.MainNotions.Inhab.Base
namespace Formalism.MainNotions.Inhab.Base
theorem _root_.solution : B.g0 ≡ 1 [MOD B.condN] := by
  obtain ⟨u, v, h⟩ := B.first_prime_norm_form; exact form_mod h
end Formalism.MainNotions.Inhab.Base
