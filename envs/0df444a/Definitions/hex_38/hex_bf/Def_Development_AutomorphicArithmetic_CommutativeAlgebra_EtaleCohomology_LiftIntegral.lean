-- Prove2me | Definitions.hex_38.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LiftIntegral
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LiftIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:38.543819+00:00
-- url     : https://prove2.me/theorems/38bf98de-e170-52db-8eaf-9fa240ffb4d1
-- title:
--   Lift Integral
-- statement:
--   Definitions and structural lemmas for Lift Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/LiftIntegral.lean

import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
namespace UpperTheory.Ru.crystallineComparison
section Alg
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
end Alg
section Sch
open CategoryTheory Limits AlgebraicGeometry
end Sch
end UpperTheory.Ru.crystallineComparison


