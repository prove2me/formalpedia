-- Prove2me | Definitions.hex_10.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CohomologyOfFiniteRepresentation
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CohomologyOfFiniteRepresentation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:07:08.697884+00:00
-- url     : https://prove2.me/theorems/10424296-0850-5cee-adfa-a16baa5446ce
-- title:
--   Cohomology Of Finite Representation
-- statement:
--   Definitions and structural lemmas for Cohomology Of Finite Representation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/CohomologyOfFiniteRepresentation.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
def powerCocycleSum {k Γ M : Type} [Field k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Representation k Γ M) (x : Γ) (m : M) : ℕ → M
  | 0 => 0
  | n + 1 => m + ρ x (powerCocycleSum ρ x m n)


