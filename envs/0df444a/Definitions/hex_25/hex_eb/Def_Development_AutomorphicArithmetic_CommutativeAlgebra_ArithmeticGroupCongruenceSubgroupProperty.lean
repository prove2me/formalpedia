-- Prove2me | Definitions.hex_25.hex_eb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ArithmeticGroupCongruenceSubgroupProperty
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ArithmeticGroupCongruenceSubgroupProperty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:46:44.780477+00:00
-- url     : https://prove2.me/theorems/25ebf9a3-0440-5627-91c9-d9946cdecae0
-- title:
--   Arithmetic Group Congruence Subgroup Property
-- statement:
--   Definitions and structural lemmas for Arithmetic Group Congruence Subgroup Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ArithmeticGroupCongruenceSubgroupProperty.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct
namespace UpperTheory.Gal.Int.Geo
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G)
end UpperTheory.Gal.Int.Geo
end


