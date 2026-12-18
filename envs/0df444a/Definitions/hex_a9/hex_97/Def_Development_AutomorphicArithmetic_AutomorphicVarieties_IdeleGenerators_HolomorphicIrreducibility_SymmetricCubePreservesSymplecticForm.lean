-- Prove2me | Definitions.hex_a9.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SymmetricCubePreservesSymplecticForm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SymmetricCubePreservesSymplecticForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:22:20.998198+00:00
-- url     : https://prove2.me/theorems/a9977788-4ae7-5a76-9b72-d7b81736efc3
-- title:
--   Symmetric Cube Preserves Symplectic Form
-- statement:
--   Definitions and structural lemmas for Symmetric Cube Preserves Symplectic Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/SymmetricCubePreservesSymplecticForm.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.Af Formalism.ConjugateSelfDual
open scoped Matrix
namespace UpperTheory.V.Sd
noncomputable def s3F {S : Type} [CommRing S] (t d : S) : S[X] :=
  X ^ 4 + C (-(t ^ 3 - 2 * t * d)) * X ^ 3 + C (2 * d ^ 3 + (t ^ 3 - 3 * t * d) * d * t) * X ^ 2 +
    C (-(d ^ 3 * (t ^ 3 - 2 * t * d))) * X ^ 1 + C (d ^ 6) * X ^ 0
section Rel
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def Rl (x y : K) : Prop := ‖y‖ ≤ 1 ∧ ‖x - y‖ < 1
end Rel
end UpperTheory.V.Sd


