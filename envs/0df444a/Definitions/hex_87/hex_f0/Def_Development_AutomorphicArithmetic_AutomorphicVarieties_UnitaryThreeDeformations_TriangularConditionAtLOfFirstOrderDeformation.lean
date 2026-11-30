-- Prove2me | Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:24.84808+00:00
-- url     : https://prove2.me/theorems/87f03f71-c70d-51ba-9f9c-13a7e936c675
-- title:
--   Triangular Condition At LOf First Order Deformation
-- statement:
--   Definitions and structural lemmas for Triangular Condition At LOf First Order Deformation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TriangularConditionAtLOfFirstOrderDeformation.lean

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
section SlopeTestRemainingChoices
variable {R : Type} [CommRing R] {m : Ideal R}
def Kil (m : Ideal R) (X : Matrix (Fin 3) (Fin 3) R) : Prop := ∀ a b, ∀ x ∈ m, x * X a b = 0
end SlopeTestRemainingChoices


