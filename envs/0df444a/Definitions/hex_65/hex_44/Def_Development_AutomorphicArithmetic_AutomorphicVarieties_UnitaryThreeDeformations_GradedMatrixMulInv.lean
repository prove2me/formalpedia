-- Prove2me | Definitions.hex_65.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GradedMatrixMulInv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GradedMatrixMulInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:33.532138+00:00
-- url     : https://prove2.me/theorems/65442c27-5249-4530-9a5c-5b79db136fcd
-- title:
--   Graded Matrix Mul Inv
-- statement:
--   Definitions and structural lemmas for Graded Matrix Mul Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GradedMatrixMulInv.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
section
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜]
end


