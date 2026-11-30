-- Prove2me | Definitions.hex_a7.hex_8b.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_Graded
-- name    : Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_Graded
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T17:24:10.548244+00:00
-- url     : https://prove2.me/theorems/a78baf98-127b-4e46-b308-3443aedab75d
-- title:
--   Graded
-- statement:
--   Definitions and structural lemmas for Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LagrangeIdealLifts/CocyclePolynomialDivision/Graded.lean

import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.LIFT
namespace GradedDegree
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {B : Base ℓ A} {M : ℕ}
end GradedDegree
end Formalism.LIFT


