-- Prove2me | Definitions.hex_32.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_QuadraticCharpolyCoeffDifference
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_QuadraticCharpolyCoeffDifference
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:38:18.742945+00:00
-- url     : https://prove2.me/theorems/32433d26-ceb5-5f27-b69c-59ab26e026a7
-- title:
--   Quadratic Charpoly Coeff Difference
-- statement:
--   Definitions and structural lemmas for Quadratic Charpoly Coeff Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/QuadraticCharpolyCoeffDifference.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_fb.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ShapeFacts
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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
noncomputable def a0F {S : Type} [CommRing S] (u : S) : S[X] :=
  X ^ 3 + C (-u) * X ^ 2 + C u * X ^ 1 + C (-1) * X ^ 0
section Rel
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def P2M_QuadraticCharpolyCoeffDifference_Rl (x y : K) : Prop := ‖y‖ ≤ 1 ∧ ‖x - y‖ < 1
end Rel
end UpperTheory.V.Sd


