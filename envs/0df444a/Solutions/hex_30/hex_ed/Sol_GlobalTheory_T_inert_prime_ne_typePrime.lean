-- Prove2me | solution 1 for GlobalTheory.T.inert_prime_ne_typePrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:08.152165+00:00
-- url     : https://prove2.me/submissions/1dcd61bf-bd6a-4d65-88a9-1e6810ca8ccf

import Mathlib
import Definitions.hex_09.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNeTypePrime
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNeTypePrimeStatement
import Theorems.hex_1e.hex_80.Thm_GlobalTheory_InertNotType_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (l : ℕ) (k : Fin 2), TwistedPlaces.InertK D l → l ≠ D.host.g k := by
  first | exact @GlobalTheory.InertNotType.main | exact GlobalTheory.InertNotType.main | (intros; apply GlobalTheory.InertNotType.main <;> assumption)
end _root_.GlobalTheory.T
