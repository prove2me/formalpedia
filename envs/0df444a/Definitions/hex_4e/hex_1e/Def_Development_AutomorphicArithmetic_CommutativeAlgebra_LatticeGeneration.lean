-- Prove2me | Definitions.hex_4e.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LatticeGeneration
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LatticeGeneration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:33.040573+00:00
-- url     : https://prove2.me/theorems/4e1e8df4-9571-51ef-aeb1-a84921e55d6f
-- title:
--   Lattice Generation
-- statement:
--   Definitions and structural lemmas for Lattice Generation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LatticeGeneration.lean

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
open UpperTheory.Gal.Int.Geo
namespace UpperTheory.ActionSupremumCommute
variable {A O M : Type} [CommRing A] [Ring O] [Algebra A O] [AddCommGroup M] [Module O M]
end UpperTheory.ActionSupremumCommute


