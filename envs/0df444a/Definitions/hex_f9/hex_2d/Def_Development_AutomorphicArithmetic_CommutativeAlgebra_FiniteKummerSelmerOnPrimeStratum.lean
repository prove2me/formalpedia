-- Prove2me | Definitions.hex_f9.hex_2d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOnPrimeStratum
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOnPrimeStratum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:08:01.394522+00:00
-- url     : https://prove2.me/theorems/f92de9b2-e93a-5581-9a5c-d4edb33e5370
-- title:
--   Finite Kummer Selmer On Prime Stratum
-- statement:
--   Definitions and structural lemmas for Finite Kummer Selmer On Prime Stratum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOnPrimeStratum.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_40.hex_47.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SpecializationTensorRingHomProperties
import Definitions.hex_15.hex_27.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSpecializationOfEvalNeZero
import Definitions.hex_f5.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TensorDedekindLocalUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct
section Spz
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
  {R : Subalgebra k L} {φ : R →ₐ[k] k}
end Spz


